import FreeDeferred
/-! Bring a target with a different final cut down to a smaller target. -/
namespace BM.Table.Free.Deferred.Maps
set_option autoImplicit false
variable {h i j r : Nat} {A B : Table h} {f : Nat → Nat}

theorem lower (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (hb2 : 1 < B.top) (ne : ¬(A.top = B.top ∧ f A.root = B.root)) :
    Maps A B.lower f := by
  have hb := a.live hl he
  have htop := a.top_le hl he
  refine ⟨a.zero,by rw [hb.lower_n]; exact a.bound,a.mono,?_,?_⟩
  · intro i hi r hr
    apply Chain.step
    rcases Nat.eq_or_lt_of_le hi with e|l
    · subst i
      rw [he,hb.lower_last]
      by_cases gt : A.top < r
      · rw [top_zero gt,a.zero]; exact .zero _ _ _
      by_cases lt : r < B.top
      · rw [seam,if_pos lt]
        have c := a.next (Nat.le_refl _) hr
        rw [he] at c
        exact c.same fun j _ hj => lower_old (Nat.lt_of_le_of_lt hj (B.lt hb.npos _)) _
      have ht : A.top = B.top := by omega
      have rt : r = A.top := by omega
      subst r
      have c := a.next (Nat.le_refl _) hr
      rw [he,← hl.root_eq,ht,← hb.root_eq] at c
      rw [← hl.root_eq,seam,if_neg lt,ht]
      exact (c.next (fun e => ne ⟨ht,e.symm⟩)).same fun j _ hj =>
        lower_old (Nat.lt_of_le_of_lt hj (Nat.lt_trans (B.lt hb.pos _) hb.lt)) _
    rw [lower_old (a.before l)]
    exact (a.next hi hr).same fun j _ hj =>
      lower_old (Nat.lt_of_le_of_lt hj (Nat.lt_of_le_of_lt (B.le _ _) (a.before l))) _
  intro i hi
  obtain ⟨j,hj,v,e⟩ := a.low hi
  refine ⟨j,hj,v,e.same ?_⟩
  intro w le
  rcases Nat.eq_or_lt_of_le (Nat.le_trans le (a.size hj)) with rfl|lt
  · rw [hb.lower_last,seam,if_pos hb2]
  exact lower_old lt _

theorem smaller {x y z : Nat} (c : Reach B z x y) (hy : 0 < y) (ne : y ≠ x) :
    ∃ w, x ≤ w ∧ w ≤ z ∧ B.p w 1 < x ∧ Reach B z (B.p w 1) y := by
  cases c with
  | refl => contradiction
  | zero => omega
  | step a b l t => exact ⟨_,a,b,l,t⟩

theorem jump (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = 1) (hb : B.top = 1) (ne : f A.root ≠ B.root) :
    ∃ g, Maps A (B.expand 1) g := by
  have l := a.live hl he
  have d : Ready A B f := a.ready_low (Nat.le_of_eq ht)
  have c := a.end_low he hl.npos
  have e₁ : A.root = A.p A.n 1 := by rw [hl.root_eq,ht]
  have e₂ : B.root = B.p B.n 1 := by rw [l.root_eq,hb]
  rw [← e₁,← e₂] at c
  have fr := a.pos hl.pos (Nat.le_of_lt hl.lt)
  obtain ⟨w,hw,hw',lt,b⟩ : ∃ w, B.root ≤ w ∧ w < B.n ∧ B.p w 1 < B.root ∧
      Reach B (B.n-1) (B.p w 1) (f A.root) := by
    obtain ⟨w,h₁,h₂,l',b⟩ := smaller c fr ne
    exact ⟨w,h₁,by have := l.npos; omega,l',b⟩
  let x := w + B.w
  have big : B.n ≤ x := by unfold x; have := l.root_w; omega
  have xin : x ≤ (B.expand 1).n := by
    rw [l.expand_n,Nat.one_mul]
    unfold x; omega
  have wx : (B.expand 1).p x 1 = B.p w 1 := by
    unfold x
    rw [← Nat.one_mul B.w]
    rcases Nat.eq_or_lt_of_le hw with eq|gt
    · subst w
      exact l.expand_head (Nat.le_refl _) (Nat.le_of_eq hb)
    rw [l.expand_copy gt hw' (Nat.le_refl _),move_lt lt]
  let g := fun i => if i < A.n then f i else x
  have old : ∀ {i}, i < A.n → g i = f i := fun t => if_pos t
  have last : g A.n = x := if_neg (Nat.lt_irrefl _)
  have z : g 0 = 0 := (old hl.npos).trans a.zero
  refine ⟨g,z,by rw [last]; exact xin,?_,?_,?_⟩
  · intro i j ij jn
    rw [old (Nat.lt_of_lt_of_le ij jn)]
    rcases Nat.eq_or_lt_of_le jn with rfl|jlt
    · rw [last]
      exact Nat.lt_of_lt_of_le (a.before ij) big
    rw [old jlt]; exact a.mono ij jn
  · intro i hi r hr
    rcases Nat.eq_or_lt_of_le hi with rfl|il
    · rw [top_zero (by omega : A.top < r),z]; exact .zero _ _ _
    rw [old il,old (Nat.lt_of_le_of_lt (A.le _ _) il)]
    exact (a.high hi hr).expand_old (a.before il) _
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|il
  · refine ⟨A.n,Nat.le_refl _,Via.refl _,?_⟩
    rw [last,← e₁,old hl.lt]
    refine .step (Nat.le_refl _) (Nat.le_refl _) (by rw [wx]; omega) ?_
    rw [wx]
    exact (b.same (Q:=B.expand 1) (fun _ hw'' =>
      expand_old (by have := l.npos; omega) _ _)).weak (by omega)
  obtain ⟨j,hj,v,e⟩ := d il
  refine ⟨j,Nat.le_of_lt hj,v,?_⟩
  rw [old il,old hj,old (Nat.lt_of_le_of_lt (A.le _ _) il)]
  exact e.same (fun _ le => expand_old (Nat.lt_of_le_of_lt le (a.before hj)) _ _)

end BM.Table.Free.Deferred.Maps
