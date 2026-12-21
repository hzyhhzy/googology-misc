import ParenStock
/-!
Use a descending source supplied only by an embedding.
The column at the anchor may change above the shared low rows.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Hinge.emb (slot : Hinge P Q a s p q)
    (ef : Emb (P.take p) (Q.take q) f) (same : ∀ i, i ≤ a → f i = i) :
    Emb P Q (retarget p q f) := by
  have hi : (Q.take q).n = q := Nat.min_eq_left slot.ge
  have hs := slot.size
  have hp := slot.le
  have hq := slot.ge
  have ez : ∀ i, i ≤ p → f i ≤ q :=
    fun _ h => Nat.le_trans (ef.size (by rw [take_n];omega)) (Nat.le_of_eq hi)
  refine ⟨by rw [retarget_old (Nat.zero_le _),ef.zero],?_,?_,?_⟩
  · rcases Nat.eq_or_lt_of_le hp with e|e
    · rw [retarget_old (Nat.le_of_eq e.symm)];exact Nat.le_trans (ez _ (by omega)) hq
    rw [retarget_new e]
    omega
  · intro i j hij _
    have z := ef.retarget_mono hp hij
    rw [hi] at z
    exact z
  intro i hi' r hr
  by_cases e : i ≤ p
  · rw [retarget_old e,retarget_old (Nat.le_trans (P.le _ _) e),←P.take_p e]
    exact (ef.extend (Q.take_pre _)).hit (by rw [take_n];omega) _
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
  have hv : 0 < v := by omega
  rw [retarget_next hv]
  apply Chain.step
  suffices retarget p q f (P.p (p+v) r) = Q.p (q+v) r by
    rw [this];exact .refl _
  rcases slot.tail hv (by omega) _ hr with ⟨eq,h⟩|⟨u,hu,ep,eq⟩
  · rw [retarget_old (Nat.le_trans h.le slot.left),same _ h.le,eq]
  rw [ep,eq,retarget_next hu]


theorem Detached.relax (d : Detached P a s p) : Detached P a h p := by
  refine ⟨d.base,d.le,?_⟩
  intro i r pi ix hr lp
  by_cases l : r≤h
  · exact .of_le (d.safe pi ix hr lp).le l
  rw [P.above (by omega : h<r)];exact .zero _ _ _

theorem Hinge.frontEmb (w : Hinge P Q a s p q) (_pos : 0<a)
    (above : ∀ r, 0<r → s≤r → Chain Q r a (P.p a r)) :
    Emb (P.take a) (Q.take q) id := by
  have ap := Nat.le_trans w.left w.le
  have aq := w.right
  have qq := w.ge
  refine ⟨rfl,by simp only [id,take_n];omega,fun e _ => e,?_⟩
  intro x hx r hr
  rw [take_n] at hx
  rw [P.take_p (by omega : x≤a)]
  apply Chain.cut _ (Q.take_pre _) (by simp only [id,take_n];omega)
  change Chain Q r x (P.p x r)
  by_cases e : x=a ∧ s≤r
  · rw [e.1];exact above _ hr e.2
  rw [w.fixed (by unfold Safe;omega : Safe a (s-1) r x)]
  exact .one _ _ _

variable [R : Rank h]
theorem Hinge.liftDesc (w : Hinge P Q a s p q) (mp : P.Marked) (mq : Q.Marked)
    (b : Rebase X (P.take p) i a f) (up : Emb Y (Q.take q) g)
    (bg : Emb (P.take a) (Q.take q) id)
    (same : ∀ x, x≤i → f x=g x) (sep : i<Y.n → a<g (i+1)) (iy : i≤Y.n)
    (old : X.take i=Y.take i) (my : Y.Marked) (desc : Desc Y X) : P ≼ʳ Q := by
  have hfront : Emb (Y.take i) (P.take a) f := by
    have j := b.background
    rw [take_take,Nat.min_eq_right w.left,old] at j
    exact j
  have n : (P.take a).n=a := Nat.min_eq_left (Nat.le_trans w.left w.le)
  have c := hfront.join iy
  rw [n] at c
  let U := (P.take a).join Y i f
  have ubg : U.take a=P.take a := by
    have e := (P.take a).join_take Y i f;rw [n] at e;exact e
  have mu : U.Marked := c.marked my (by rw [ubg];exact mp.take _)
  have rel : Slot P (P.stitch U p) a h p U.n := w.detached.relax.slot c.target
    (fun _ _ e => common_initial ubg e.le _)
  have near : Slot P (P.stitch U p) a s p U.n := w.detached.slot c.target
    (fun _ _ e => common_initial ubg e.le _)
  have e := (P.stitch_pre U p).take_eq
  have mm := rel.flip.marked mp (by rw [e];exact mu)
  have adj := near.flip.hinge.trans w
  have head : Emb ((P.stitch U p).take U.n) (Q.take q) (combo i a id g) := by
    rw [e]
    apply c.combine (by rw [ubg];exact bg) up
    · intro j hj;exact (retarget_old hj _ _).trans (same j hj)
    exact sep
  refine Weak.trans ?_ ((adj.emb head (fun _ hi => combo_old hi)).rank mq)
  apply rel.transport mp mm b (g:=retarget i a f) _ old
    (fun _ hi => (retarget_old hi _ _).symm) my desc
  rw [e];exact c

end BM.Table
