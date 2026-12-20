import BMOrbit
/-!
Transfer a critical seam calculation to the actual input, including
all intermediate columns in the same-width descent.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

structure Stage (P C G : Table h) (d : Nat) : Prop extends Orbit C G d where
  input : P.Ordinary
  steps : Fall P C

theorem Orbit.base (c : Orbit C G d) : Stage C C G d := ⟨c,c.ordinary,.refl _⟩

namespace Stage

theorem n (w : Stage P C G d) : P.n = C.n := w.steps.common.len

theorem active (w : Stage P C G d) : P.Live := w.steps.live w.critical.live

theorem bad (w : Stage P C G d) : ¬P.Standard := fun st => w.critical.bad (st.desc w.steps.desc)

theorem before (w : Stage P C G d) : P.drop.Standard := by
  rw [←w.steps.drop];exact w.critical.drop

theorem ant (w : Stage P C G d) (e : P ≠ C) : Stage P.lower C G d :=
  ⟨w.toOrbit,w.input.lower,((w.steps.eq_or_lower).resolve_left e).2⟩

theorem prior (w : Stage P C G d) (hi : i < G.n) (r : Nat) : P.p i r = G.p i r :=
  (w.steps.common.past (by have := w.n;have := w.le;have := w.left;omega) r).trans (w.old hi r)

theorem prev (w : Stage P C G d) (hi : i < P.n) (r : Nat) :
    P.p i r = (G.pump d).p i r :=
  (w.steps.common.past hi r).trans (w.track (by rw [←w.n];exact hi) r)

theorem trail (w : Stage P C G d) : Fall P C.lower :=
  w.steps.trans (Fall.lower w.critical.live)

theorem through (w : Stage P C G d) (e : C.n = G.root+d*G.w) :
    G.top < P.top ∧ ∀ r, r ≤ G.top → P.p P.n r = C.lower.p C.lower.n r := by
  have cs := w.seam e
  have g := w.live.pump (d-1)
  have c := w.toOrbit
  have ep := w.input
  have trail := w.steps
  clear w
  induction trail with
  | refl =>
    have ht := c.high e
    exact ⟨ht,fun r hr => (c.critical.live.lower_low (Nat.lt_of_le_of_lt hr ht)).symm⟩
  | @step X Y l t ih =>
    obtain ⟨_,lo⟩ := ih e cs c ep.lower
    have hw : Common X (G.pump (d-1)) := by
      have f := t.common.trans (Fall.lower c.critical.live).common
      rw [cs] at f
      exact (Fall.lower l).common.trans (f.trans (Fall.lower g).common.flip)
    have ht : G.top < X.top := by
      by_cases le : X.top ≤ G.top
      · have f := (c.live.ceiling c.std (d-1)).forced hw ep
          (c.std.ordinary.pump c.live _) l g (by rw [c.live.pump_top];exact le) (by
            intro r hr
            rw [c.live.pump_top] at hr
            rw [lo r hr,cs,g.lower_n,g.lower_last])
        have b := t.desc.noLess
        rw [f,←cs] at b
        exact False.elim (b c.critical.live.lower_diff.lex)
      omega
    exact ⟨ht,fun r hr => (l.lower_low (by omega : r < X.top)).symm.trans (lo r hr)⟩

end Stage
end BM.Table
