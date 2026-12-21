import ParenPeriod
/-!
A marked source above a standard matrix always reaches it by
actual expansions. At a disagreement the target's ordinary
interval property suffices on the row below the controller.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Diff.markedCrown (d : Diff Q P P.n P.top) (o : P.Marked) :
    Chain Q (P.top-1) P.n P.root := by
  have hl := d.live
  have hp : 0 < P.top := hl
  apply Chain.step
  rw [d.rows _ (by omega : P.top-1 < P.top)]
  exact (hl.root_chain o (Nat.sub_le _ 1)).same
    fun _ _ hu => d.cols _ (Nat.lt_of_le_of_lt hu (P.lt hl.npos _)) _

theorem Diff.markedPeer (d : Diff Q P P.n P.top) (o : P.Marked) (g : Q.Ordinary) :
    Chain Q P.top (P.p P.n P.top) (Q.p P.n P.top) := by
  rw [←d.live.root_eq]
  have c := d.markedCrown o
  have e := d.lt
  rw [←d.live.root_eq] at e
  have h0 := d.rpos
  have pred : P.top-1+1 = P.top := by omega
  have cc : Chain Q (P.top-1+1) P.n (Q.p P.n P.top) := by
    rw [pred]; exact .one _ _ _
  have q := g.interval d.left cc c (Nat.le_of_lt e)
  rw [pred] at q
  exact q

theorem Diff.markedGap (d : Diff Q P P.n r) (o : P.Marked) (g : Q.Good)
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
  have c := d.markedPeer o g.ordinary
  rw [← hl.root_eq] at c f
  have lim := (c.next (Nat.ne_of_gt f)).le
  have eq : ∀ i, P.top ≤ i → (P.expand k).p P.n i = Q.p P.root i := by
    intro i hi
    rw [hl.expand_seam hk,seam,if_neg (Nat.not_lt.mpr hi),d.cols _ hl.lt]
  rw [eq _ high] at y
  rcases Nat.eq_or_lt_of_le high with he|he
  · subst s; omega
  have pair : Q.Pair (P.top-1) P.root P.n := by
    refine ⟨by have := P.top_le; omega, hl.pos,hl.lt,d.left,d.markedCrown o,?_⟩
    rw [show P.top-1+1 = P.top by omega,← e.rows _ he,eq _ (Nat.le_refl _)]
  have le := (g.order (Nat.zero_le _) pair).lead s (by omega)
    (fun i hi hi' => (e.rows _ hi').symm.trans (eq i (by omega)))
  omega

theorem Diff.notBelowMarked (d : Diff Q P P.n r) (o : P.Marked) (g : Q.Good) :
    ¬ P.expand Q.n ≺ₗ Q := by
  have hp := d.live
  have hq : 0 < Q.n := Nat.lt_of_lt_of_le d.pos d.left
  intro l
  have le : Q.n ≤ (P.expand Q.n).n := by
    rw [hp.expand_n]
    have z := Nat.mul_le_mul_left Q.n hp.wpos
    rw [Nat.mul_one] at z
    omega
  obtain ⟨x,s,e⟩ : ∃ x s, Diff (P.expand Q.n) Q x s := ⟨_,_,l.difference le⟩
  rcases Nat.lt_trichotomy x P.n with h|h|h
  · have f := e.lt
    rw [expand_old h,d.cols x h] at f
    omega
  · subst x; exact d.markedGap o g e hq
  exact hp.noMarkedLater o g e h

variable [R : Rank h]

include R in
theorem Marked.reaches_good (o : P.Marked) (g : Q.Good) (e : ¬ P ≺ₗ Q) :
    Desc P Q := by
  induction P using (Below.wellFounded h).induction with
  | h P ih =>
    rcases (lex_total P Q).resolve_left e with f|f
    · subst P; exact .refl _
    rcases f with ⟨_,p⟩ | ⟨i,r,d⟩
    · exact p.desc
    have eq : (P.take i).n = i := Nat.min_eq_left d.right
    have dd : Diff Q (P.take i) (P.take i).n r := by
      rw [eq]
      exact d.rightPre (P.take_pre _) (Nat.le_of_eq eq.symm)
    have ht := expand_step dd.live.npos Q.n
    have ds := (P.desc_take i).last ht
    have lt := ht.below.thenWeak (P.desc_take i).weak
    exact ds.trans (ih _ lt (o.desc ds) (dd.notBelowMarked (o.take _) g))

include R in
theorem Marked.reaches (o : P.Marked) (s : Q.Standard) (e : ¬ P ≺ₗ Q) :
    Desc P Q := o.reaches_good s.good e

include R in
theorem Marked.go (o : P.Marked) (s : Q.Standard) (l : Q ≺ₗ P)
    (k : Nat) (hk : Q.n ≤ k) : Desc (P.expand k) Q :=
  (o.expand _).reaches s ((o.reaches s l.asymm).term (Ne.symm l.ne) hk)

theorem Marked.lex_bound (o : P.Marked) (st : Q.Standard) (eq : P ≈ʳ Q) :
    ¬Q ≺ₗ P :=
  fun l => eq.1 ((o.reaches st l.asymm).strict (Ne.symm l.ne))

end BM.Table
