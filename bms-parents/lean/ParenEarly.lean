import ParenBlock
/-!
An early witness is immediately after the part being replaced.
Before the first incoming row-one pointer, both copies of this
witness can be supplied by two independent blocks.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q g : Nat} {U V : Table h}

structure Early (P Q : Table h) (a q g : Nat) : Prop where
  pos : 0 < a
  gap : 1 < g
  tip : P.p a 1 = Q.p (q+1) 1
  small : P.p a 1 < a
  clear : ∀ r, 1 < r → P.p a r = 0
  free : ∀ i, q < i → i < q+g → Q.p i 1 ≠ a
  use : Q.p (q+g) 1 = a

def earlyRule : Rule h := fun P Q a s p q g => s = 1 ∧ p = a ∧ Early P Q a q g

theorem Early.raised (w : Early P Q a q g) (slot : Hinge P Q a 1 a q)
    (e : Q.n = q+g) (safe : Safe a 1 m u) (lp : Slide P U u d m) (lq : Slide Q V u d m) :
    Early U V (a+d) (q+d) g := by
  have := w.gap
  have := w.pos
  have lo := w.small
  have ha := safe.le
  have hq := slot.right
  have up : ∀ r, 0 < r → U.p (a+d) r = move u d (P.p a r) := by
    intro r hr
    apply lp.row ha slot.le
    intro h;have := safe.limit lp.pos h.symm;omega
  refine ⟨by omega,w.gap,?_,by rw [up 1 (by omega),←move_ge ha d];exact move_mono lo,?_,?_,?_⟩
  · rw [up 1 (by omega),w.tip,show q+d+1=q+1+d by omega,
      lq.copy (by omega : u < q+1) (by omega)]
  · intro r hr;rw [up _ (by omega),w.clear r hr,move_lt lp.pos]
  · intro i l h
    let y := i-d
    have yq : q < y := by unfold y;omega
    have yy : y < q+g := by unfold y;omega
    rw [show i=y+d by unfold y;omega,lq.copy (by omega : u < y) (by omega)]
    have hn := w.free y yq yy
    unfold move;split <;> omega
  rw [show q+d+g=q+g+d by omega,lq.copy (by omega : u < q+g) (by omega),w.use,move_ge ha]

theorem early_lifts : StableRule (earlyRule (h := h)) := by
  intro P Q U V a s p q g u d m slot _ _ len data safe _ _ lp lq _ _ _
  obtain ⟨rfl,rfl,w⟩ := data
  exact ⟨rfl,rfl,w.raised slot len safe lp lq⟩

theorem Early.prefix (w : Early P Q a q g) (ha : a ≤ x) (hq : q+g ≤ y) :
    Early (P.take x) (Q.take y) a q g := by
  have := w.gap
  refine ⟨w.pos,w.gap,?_,?_,?_,?_,?_⟩
  · rw [P.take_p ha,Q.take_p (by omega : q+1 ≤ y),w.tip]
  · rw [P.take_p ha];exact w.small
  · intro r hr;rw [P.take_p ha,w.clear r hr]
  · intro i hi hi';rw [Q.take_p (by omega : i ≤ y)];exact w.free i hi hi'
  rw [Q.take_p hq,w.use]

theorem Early.joint (w : Early P Q a q g) (slot : Hinge P Q a 1 a q)
    (mp : P.Marked) (mq : Q.Marked) (e : q+g ≤ Q.n) :
    Joint earlyRule P Q a 1 a q g :=
  ⟨slot,mp,mq,e,rfl,rfl,w.prefix (by omega) (Nat.le_refl _)⟩

theorem Hinge.use (slot : Hinge P Q a 1 a q) (e : Q.n = q+g) (w : Early P Q a q g) :
    P.p P.n 1 = a ∧ Q.p Q.n 1 = a := by
  have he : Q.p Q.n 1 = a := by rw [e,w.use]
  have := w.gap
  have := slot.right
  have hit := slot.last (by omega) (by omega : 0 < 1)
  have same := hit.symm.same (by omega)
  exact ⟨same.1.symm.trans he,he⟩

end BM.Table
