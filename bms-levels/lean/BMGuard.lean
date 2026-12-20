import BMPaths
/-!
A rule on two finite prefixes with a protected shared tail of length g.
The lifting law checks what happens when a second copy of this rule is
needed. The prefixes of a Guard can have arbitrary further continuations.
-/
namespace BM.Table
set_option autoImplicit false

abbrev Rule (h : Nat) :=
  Table h → Table h → Nat → Nat → Nat → Nat → Nat → Prop

structure Guard {h : Nat} (W : Rule h) (P Q : Table h) (a s p q g : Nat) : Prop
    extends Slot P Q a s p q where
  markP : P.Marked
  markQ : Q.Marked
  fits : q+g ≤ Q.n
  witness : W (P.take (p+g)) (Q.take (q+g)) a s p q g

def Guarded {h : Nat} (W : Rule h) (P Q : Table h) :=
  ∃ a s p q g, Guard W P Q a s p q g

def OpenRule {h : Nat} (W : Rule h) (P Q : Table h) :=
  ∃ a s p q g, Guard W P Q a s p q g ∧ q+g < Q.n

def Lifts {h : Nat} (W : Rule h) : Prop :=
  ∀ ⦃P Q U V : Table h⦄ ⦃a s p q g u d m⦄,
    Slot P Q a s p q → P.Marked → Q.Marked → Q.n = q+g → W P Q a s p q g →
    Safe a s m u → 0 < m → 0 < d →
    Slide P U u d m → Slide Q V u d m →
    Slot U V (a+d) s (p+d) (q+d) → U.Marked → V.Marked →
    W U V (a+d) s (p+d) (q+d) g

variable {h i j k l a b c p q v x y t r s z u d m g : Nat}
  {P Q U V : Table h} {W : Rule h}

theorem take_same (i : Nat) (hi : i ≤ P.n) (hi' : i ≤ Q.n)
    (f : ∀ j, j ≤ i → ∀ r, P.p j r = Q.p j r) : P.take i = Q.take i := by
  apply Table.ext (by rw [take_n,take_n];omega)
  intro j _ hj r _ _
  rw [take_n] at hj
  rw [P.take_p (by omega : j ≤ i),Q.take_p (by omega : j ≤ i),f j (by omega)]

theorem take_turn (e : i < P.n) : P.turn.take i = P.take i :=
  take_same i (by rw [turn_n];omega) (by omega)
    (fun _ hj => turn_old (Nat.lt_of_le_of_lt hj e))

theorem take_lower (e : i < P.n) (hl : P.Live) : P.lower.take i = P.take i :=
  take_same i (by rw [hl.lower_n];omega) (by omega)
    (fun _ hj => lower_old (Nat.lt_of_le_of_lt hj e))

theorem take_drop (e : i < P.n) : P.drop.take i = P.take i := by
  rw [drop,take_take,Nat.min_eq_right (by omega : i ≤ P.n-1)]

namespace Guard

theorem endP (w : Guard W P Q a s p q g) : p+g ≤ P.n := by
  have := w.fits
  have := w.size
  omega

theorem exact (w : Guard W P Q a s p q g) (eq : Q.n = q+g) : W P Q a s p q g := by
  have f := w.witness
  have := w.size
  rw [take_all _ (by omega : P.n ≤ p+g),take_all _ (by omega : Q.n ≤ q+g)] at f
  exact f

theorem cut (w : Guard W P Q a s p q g) (hz : g ≤ z) :
    Guard W (P.take (p+z)) (Q.take (q+z)) a s p q g := by
  refine ⟨w.keep z,w.markP.take _,w.markQ.take _,by rw [take_n];have := w.fits;omega,?_⟩
  rw [take_take,take_take,Nat.min_eq_right (by omega : p+g ≤ p+z),
    Nat.min_eq_right (by omega : q+g ≤ q+z)]
  exact w.witness

theorem drop (w : Guard W P Q a s p q g) (e : q+g < Q.n) :
    Guard W P.drop Q.drop a s p q g := by
  have := w.size
  refine ⟨w.toSlot.drop (by omega),w.markP.take _,w.markQ.take _,by rw [drop_n];omega,?_⟩
  rw [take_drop (by omega : p+g < P.n),take_drop e]
  exact w.witness

theorem second (w : Guard W P Q a s p q g) (o : Outer P Q a s p q) (lift : Lifts W) :
    Guard W (P.blend Q) Q.turn (a+Q.w) s (p+Q.w) (q+Q.w) g := by
  have hp := o.marked w.markP
  have hq := w.markQ.turn o.liveQ
  have := w.endP
  have := w.fits
  have := o.safe.le
  have := w.left
  have := w.right
  have new : Slot ((P.blend Q).take (p+g+Q.w)) (Q.turn.take (q+g+Q.w))
      (a+Q.w) s (p+Q.w) (q+Q.w) := by
    rw [show p+g+Q.w=p+Q.w+g by omega, show q+g+Q.w=q+Q.w+g by omega]
    exact o.second.keep _
  refine ⟨o.second,hp,hq,by rw [turn_n];omega,?_⟩
  rw [show p+Q.w+g=p+g+Q.w by omega,show q+Q.w+g=q+g+Q.w by omega]
  exact lift (w.keep g) (w.markP.take _) (w.markQ.take _) (Nat.min_eq_left w.fits)
    w.witness o.safe o.liveQ o.liveQ.wpos
    (o.slide.cut (by omega) w.endP) ((o.liveQ.slide w.markQ).cut (by omega) w.fits)
    new (hp.take _) (hq.take _)

theorem first (w : Guard W P Q a s p q g) (o : Outer P Q a s p q) (e : q+g < Q.n) :
    Guard W P.turn (P.blend Q) a s p q g := by
  have := w.size
  have := o.short
  refine ⟨o.first,w.markP.turn o.liveP,o.marked w.markP,by omega,?_⟩
  have eq : (P.blend Q).take (q+g) = Q.take (q+g) :=
    take_same _ (by omega) (by omega) fun _ hj => o.old (by omega)
  rw [take_turn (by omega : p+g < P.n),eq]
  exact w.witness

theorem inner (w : Guard W P Q a s p q g) (e : q+g < Q.n)
    (hl : Q.Live) (hu : q < Q.root) : Guard W P.turn Q.turn a s p q g := by
  have := w.size
  refine ⟨w.inner_turn (by omega) hl hu,w.markP.turn (w.live (by omega) hl),
    w.markQ.turn hl,by rw [turn_n];omega,?_⟩
  rw [take_turn (by omega : p+g < P.n),take_turn e]
  exact w.witness

end Guard
end BM.Table
