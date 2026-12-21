import BMGenuine
import BMDescent
/-!
The lowering T skips no admissible single-column continuation.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s : Nat} {P Q : Table h}

theorem Chain.distinct (c : Chain P r a b) (h : 0 < b) (l : b < a) :
    P.p b r < P.p a r :=
  Nat.lt_of_lt_of_le (P.lt h _) (c.next (Nat.ne_of_gt l)).le

theorem Ordinary.peer (o : P.Ordinary) (g : Q.Ordinary) (hi : i ≤ P.n) (hi' : i ≤ Q.n)
    (hr : 0 < r) (prev : ∀ x, x < i → P.p x r = Q.p x r)
    (row : P.p i (r-1) = Q.p i (r-1)) (hp : Q.p i r ≤ P.p i r) :
    Chain Q r (P.p i r) (Q.p i r) := by
  obtain _|r := r
  · omega
  have c := o i hi r
  rw [Nat.add_sub_cancel] at row
  rw [row] at c
  by_cases h0 : i = 0
  · simp only [h0,zero]; exact .refl _
  have d : Chain Q (r+1) (Q.p i r) (P.p i (r+1)) :=
    c.same fun x _ hx => (prev x (Nat.lt_of_le_of_lt hx (Q.lt (by omega) _))).symm
  exact (g i hi' r).squeeze d hp

theorem Diff.peer (d : Diff Q P i r) (o : P.Ordinary) (g : Q.Ordinary) :
    Chain Q r (P.p i r) (Q.p i r) :=
  o.peer g d.right d.left d.rpos (fun x hx => (d.cols x hx r).symm)
    (d.rows _ (by have := d.rpos; omega)).symm (Nat.le_of_lt d.lt)

theorem Diff.top_le (d : Diff Q P P.n r) : r ≤ P.top := by
  by_cases e : P.top < r
  · have f := d.lt
    rw [top_zero e] at f
    omega
  omega

theorem Diff.live (d : Diff Q P P.n r) : P.Live :=
  Nat.lt_of_lt_of_le d.rpos d.top_le

theorem Diff.crown (d : Diff Q P P.n P.top) (o : P.Ordinary) :
    Chain Q (P.top-1) P.n P.root := by
  have hl := d.live
  have hp : 0 < P.top := hl
  apply Chain.step
  rw [d.rows _ (by omega : P.top-1 < P.top)]
  exact (hl.root_chain o.marked (Nat.sub_le _ 1)).same
    fun _ _ hu => d.cols _ (Nat.lt_of_le_of_lt hu (P.lt hl.npos _)) _

theorem Diff.gap_lead (d : Diff Q P P.n r) (o : P.Ordinary) (g : Q.Ordinary)
    (ok : Q.Pair (P.top-1) P.root P.n → Q.InOrder (P.top-1) P.root P.n)
    (e : Diff (P.expand k) Q P.n s) (hk : 0 < k) : False := by
  have hl := d.live
  have hm : 0 < P.top := hl
  have dg := hl.term_diff hk
  have f := d.lt
  have y := e.lt
  have ht := d.top_le
  have high : P.top ≤ s := by
    by_cases low : s < P.top
    · rw [dg.rows _ low] at y
      rcases Nat.lt_trichotomy r s with z|z|z
      · rw [← e.rows _ z,dg.rows _ (by omega : r < P.top)] at f
        omega
      · subst s; omega
      rw [d.rows _ z] at y
      omega
    omega
  have he : r = P.top := by
    by_cases z : r < P.top
    · rw [← e.rows _ (by omega : r < s),dg.rows _ z] at f
      omega
    omega
  subst r
  have c := d.peer o g
  rw [← hl.root_eq] at c f
  have lim := (c.next (Nat.ne_of_gt f)).le
  have eq : ∀ i, P.top ≤ i → (P.expand k).p P.n i = Q.p P.root i := by
    intro i hi
    rw [hl.expand_seam hk,seam,if_neg (Nat.not_lt.mpr hi),d.cols _ hl.lt]
  rw [eq _ high] at y
  rcases Nat.eq_or_lt_of_le high with he|he
  · subst s; omega
  have pair : Q.Pair (P.top-1) P.root P.n := by
    refine ⟨by have := P.top_le; omega, hl.pos,hl.lt,d.left,d.crown o,?_⟩
    rw [show P.top-1+1 = P.top by omega,← e.rows _ he,eq _ (Nat.le_refl _)]
  have le := (ok pair).lead s (by omega)
    (fun i hi hi' => (e.rows _ hi').symm.trans (eq i (by omega)))
  omega

theorem Diff.gap (d : Diff Q P P.n r) (o : P.Ordinary) (g : Q.Good)
    (e : Diff (P.expand k) Q P.n s) (hk : 0 < k) : False :=
  d.gap_lead o g.ordinary (g.order (Nat.zero_le _)) e hk

end BM.Table
