import FreeDeferred
/-! Take one extra turn in the target at a higher cut. Move the source
image into the new copy to discharge every use of the last column. -/
namespace BM.Table.Free.Deferred.Maps
set_option autoImplicit false
variable {h i j r x y : Nat} {A B : Table h} {f : Nat → Nat}

theorem moved_high (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked)
    (hi : x ≤ B.n) (hr : 1 < r) (c : Chain B r x y) :
    Chain B.turn r (move B.root B.w x) (move B.root B.w y) := by
  have l := a.live hl he
  apply c.map _
  intro t _ le
  rcases Nat.lt_trichotomy t B.root with lt|eq|gt
  · rw [move_lt lt,move_lt (Nat.lt_of_le_of_lt (B.le _ _) lt)]
    exact (Chain.one B r t).turn_old (Nat.lt_trans lt l.lt)
  · subst t
    rw [move_self,l.root_w,move_lt (B.lt l.pos _)]
    apply Chain.step
    rw [l.turn_seam,seam]
    split
    · rename_i lt
      exact ((a.back_high hl he ht hu hm hr lt).trans
        (Chain.one B r B.root)).turn_old (B.lt l.npos _)
    exact .refl _
  rw [move_ge (Nat.le_of_lt gt)]
  apply Chain.step
  rw [l.turn_copy gt (Nat.le_trans le hi)]
  exact .refl _

theorem skip (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked) (big : 1 < A.top) :
    ∃ g, Maps A B.turn g ∧ Ready A B.turn g ∧ g A.n = B.turn.n ∧
      g A.root = B.turn.root := by
  have l := a.live hl he
  let g := fun i => move B.root B.w (f i)
  have gn : g A.n = B.turn.n := by
    unfold g; rw [he,move_ge (Nat.le_of_lt l.lt),turn_n]
  have gu : g A.root = B.n := by unfold g; rw [hu,move_self,l.root_w]
  have old : ∀ {i}, i < A.root → g i = f i := by
    intro i hx
    have c := a.mono hx (Nat.le_of_lt hl.lt)
    rw [hu] at c
    exact move_lt c _
  have all : ∀ i, i ≤ B.n → B.turn.p i 1 = B.p i 1 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · rw [l.turn_seam,seam,if_pos (by omega : 1 < B.top)]
    exact turn_old lt 1
  have back := a.back_low hl he hu hm
  have active : Ready A B.turn g := by
    intro i hi
    obtain ⟨j,hj,v,e⟩ := a.low (Nat.le_of_lt hi)
    rcases Nat.eq_or_lt_of_le hj with last|lt
    · subst j
      obtain ⟨_,c⟩ := v.last hi
      rw [he] at e
      refine ⟨A.root,hl.lt,c,?_⟩
      have le := c.le
      have bound : A.p i 1 < A.root := by
        rcases Nat.eq_or_lt_of_le le with rfl|lt
        · exact A.lt hl.pos _
        exact Nat.lt_of_le_of_lt (A.le _ _) lt
      rw [gu,old bound]
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · subst i
        rw [gu]
        rw [hu] at e
        exact ((Reach.one B (Nat.le_refl _)).trans (back.trans e)).same all
      rw [old lt]
      exact e.same all
    exact ⟨j,lt,v,e.turn_move (a.size hj) l (fun _ => back)⟩
  refine ⟨g,⟨(old hl.pos).trans a.zero, Nat.le_of_eq gn,
      fun hij hj => move_mono (a.mono hij hj),?_,?_⟩,active,gn,by rw [gu,l.turn_root]⟩
  · intro i hi r hr
    exact a.moved_high hl he ht hu hm (a.size hi) hr (a.high hi hr)
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · exact ⟨A.n,Nat.le_refl _,Via.refl _,(a.reach (Nat.le_refl _)).turn_move
      a.bound l (fun _ => back)⟩
  obtain ⟨j,hj,e⟩ := active lt
  exact ⟨j,Nat.le_of_lt hj,e⟩

end BM.Table.Free.Deferred.Maps
