import FreeDeferredShift
/-! Once the prefix needs no witness at the last column,
the same property persists through any number of paired turns. -/
namespace BM.Table.Free.Deferred.Maps
open Emb
set_option autoImplicit false
variable {h i j r : Nat} {A B : Table h} {f : Nat → Nat}

theorem turn (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked) (d : Ready A B f) :
    Maps A.turn B.turn (extendTurn A B f) ∧ Ready A.turn B.turn (extendTurn A B f) ∧
    extendTurn A B f A.turn.n = B.turn.n ∧
    extendTurn A B f A.turn.root = B.turn.root := by
  have hb := a.live hl he
  let F := extendTurn A B f
  have hn := hl.npos
  have hW := hl.root_w
  have hW' := hb.root_w
  have hs : F A.n = B.n := by
    unfold F extendTurn
    rw [if_neg (Nat.lt_irrefl _),show A.n-A.w=A.root by omega,hu,hW']
  have hn' : F A.turn.n = B.turn.n := by
    simp [F,extendTurn,he,show ¬A.n+A.w<A.n by omega]
  have ho : ∀ i, i < A.n → F i = f i := fun i hi => if_pos hi
  have hnew : ∀ i, A.n ≤ i → F i = f (i-A.w) + B.w :=
    fun _ hi => if_neg (Nat.not_lt.mpr hi)
  have shift : ∀ j, j ≤ A.n → F (move A.root A.w j) = move B.root B.w (f j) := by
    intro j hj
    by_cases hlt : j < A.root
    · have hj' := a.mono hlt (Nat.le_of_lt hl.lt)
      rw [hu] at hj'
      rw [move_lt hlt,ho _ (Nat.lt_trans hlt hl.lt),move_lt hj']
    have hj' := a.weak (by omega : A.root ≤ j) hj
    rw [hu] at hj'
    rw [move_ge (by omega : A.root ≤ j),hnew _ (by omega),Nat.add_sub_cancel,move_ge hj']
  have back := a.back_low hl he hu hm
  have rd : Ready A.turn B.turn F := by
    intro i hi
    rw [turn_n] at hi
    by_cases lt : i < A.n
    · obtain ⟨j,hj,v,e⟩ := d lt
      refine ⟨j,by rw [turn_n]; omega,v.same (fun x _ le =>
        turn_old (Nat.lt_of_le_of_lt le hj)),?_⟩
      rw [ho j hj,ho i lt,turn_old lt,ho _ (Nat.lt_of_le_of_lt (A.le _ _) lt)]
      exact e.old (a.before hj)
    by_cases middle : i = A.n ∧ 1 < A.top
    · rcases middle with ⟨rfl,big⟩
      refine ⟨A.n,by rw [turn_n]; have := hl.wpos; omega,Via.refl _,?_⟩
      rw [hs,hl.turn_seam,seam,if_pos big,ho _ (A.lt hn _)]
      have c := a.reach (Nat.le_refl _)
      rw [he] at c
      apply c.same
      intro x le
      rcases Nat.eq_or_lt_of_le le with rfl|l
      · rw [hb.turn_seam,seam,if_pos (by omega : 1 < B.top)]
      exact turn_old l _
    let x := i-A.w
    have hx : A.root ≤ x := by unfold x; omega
    have hx' : x < A.n := by unfold x; omega
    have ix : i = x + A.w := by unfold x; omega
    have eq : A.turn.p i 1 = move A.root A.w (A.p x 1) := by
      rcases Nat.eq_or_lt_of_le hx with e|gt
      · rw [← e,show i = A.n by omega,hl.turn_seam,seam,if_neg (by omega : ¬1 < A.top),
          move_lt (A.lt hl.pos _)]
      rw [ix,hl.turn_copy gt (Nat.le_of_lt hx')]
    obtain ⟨j,hj,v,e⟩ := d hx'
    have jlo := Nat.le_trans hx v.le
    refine ⟨j+A.w,by rw [turn_n]; omega,by rw [ix]; exact v.turn hl hx (Nat.le_of_lt hj),?_⟩
    rw [eq,ix,← move_ge hx,← move_ge jlo,shift _ (Nat.le_of_lt hj),
      shift _ (Nat.le_of_lt hx'),shift _ (Nat.le_trans (A.le _ _) (Nat.le_of_lt hx'))]
    exact e.turn_move (a.size (Nat.le_of_lt hj)) hb (fun _ => back)
  change Maps A.turn B.turn F ∧ Ready A.turn B.turn F ∧ F A.turn.n = B.turn.n ∧ F A.turn.root = B.turn.root
  refine ⟨⟨by rw [ho _ hn,a.zero],Nat.le_of_eq hn',?_,?_,?_⟩,rd,hn',?_⟩
  · intro i j hij hj
    rw [turn_n] at hj
    by_cases hy : j < A.n
    · rw [ho _ (by omega),ho _ hy]; exact a.mono hij (by omega)
    rw [hnew j (by omega)]
    by_cases hx : i < A.n
    · rw [ho _ hx]
      have h1 := a.mono hx (Nat.le_refl _)
      have h2 := a.weak (by omega : A.root ≤ j-A.w) (by omega)
      omega
    rw [hnew _ (by omega)]
    exact Nat.add_lt_add_right (a.mono (by omega) (by omega)) _
  · intro i hi r hr
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i A.n with hx | hx | hx
    · have hy : f i < B.n := by rw [←he]; exact a.mono hx (Nat.le_refl _)
      rw [ho _ hx,turn_old hx,ho _ (Nat.lt_of_le_of_lt (A.le _ _) hx)]
      exact (a.high (Nat.le_of_lt hx) hr).turn_old hy
    · subst i
      apply Chain.step
      rw [hs,hb.turn_seam,hl.turn_seam,seam,seam,← ht]
      by_cases hy : r < A.top
      · rw [if_pos hy,if_pos hy,ho _ (A.lt hn _)]
        have c := a.next (Nat.le_refl _) hr
        rw [he] at c
        exact c.turn_old (B.lt hb.npos _)
      rw [if_neg hy,if_neg hy,ho _ (Nat.lt_trans (A.lt hl.pos _) hl.lt)]
      have c := a.next (Nat.le_of_lt hl.lt) hr
      rw [hu] at c
      exact c.turn_old (Nat.lt_trans (B.lt hb.pos _) hb.lt)
    · let j := i-A.w
      have hj : A.root < j := by unfold j; omega
      have hj' : j ≤ A.n := by unfold j; omega
      rw [show i = j+A.w by unfold j; omega,hl.turn_copy hj hj',
        ← move_ge (Nat.le_of_lt hj) A.w,shift _ hj',shift _ (Nat.le_trans (A.le _ _) hj')]
      exact a.moved_high hl he ht hu hm (a.size hj') hr (a.high hj' hr)
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · have e := a.reach (Nat.le_refl _)
      refine ⟨A.turn.n,Nat.le_refl _,Via.refl _,?_⟩
      rw [turn_n,hl.turn_copy hl.lt (Nat.le_refl _),
        ← move_ge (Nat.le_of_lt hl.lt) A.w,shift _ (Nat.le_refl _),shift _ (A.le _ _)]
      exact e.turn_move a.bound hb (fun _ => back)
    obtain ⟨j,hj,e⟩ := rd lt
    exact ⟨j,Nat.le_of_lt hj,e⟩
  rw [hl.turn_root,hb.turn_root,hs]

theorem aligned (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked) (d : Ready A B f) (k : Nat) :
    ∃ g, Maps (A.expand k) (B.expand k) g := by
  have hb := a.live hl he
  have aux : ∃ g, Maps (A.pump k) (B.pump k) g ∧ Ready (A.pump k) (B.pump k) g ∧
      g (A.pump k).n = (B.pump k).n ∧ g (A.pump k).root = (B.pump k).root := by
    induction k with
    | zero => exact ⟨f,a,d,he,hu⟩
    | succ k ih =>
      obtain ⟨g,e,v,n,u⟩ := ih
      exact ⟨_,turn e (hl.pump k) n (by rw [hl.pump_top,hb.pump_top,ht]) u
        (hm.pump hl k) v⟩
  obtain ⟨g,e,v,_⟩ := aux
  rw [hl.expand,hb.expand]
  exact ⟨_, e.drop v (hl.pump k).npos⟩

end BM.Table.Free.Deferred.Maps
