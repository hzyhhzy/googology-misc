import BMPoint
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

theorem Common.projected (w : Common P Q) (a v : Nat) :
    Common (P.project a v) (Q.project a v) := by
  have len : (P.project a v).n = (Q.project a v).n := by rw [project_n,project_n,w.len]
  refine ⟨len,?_⟩
  intro i hi r
  rw [P.project_past hi,Q.project_past (by rw [←len];exact hi),w.past (by rw [project_n] at hi;omega)]

namespace Deck

theorem before (w : Deck P a v s) (hr : 0 < r) (ht : r < P.point a v) :
    ¬Middle a v (P.lower.p P.lower.n r) := by
  rw [w.live.lower_low (Nat.lt_of_lt_of_le ht w.point_le),←w.low hr ht]
  have hor := no_mid a (v-a) ((P.project a v).p (P.project a v).n r)
  rw [Nat.add_sub_of_le w.av] at hor
  exact hor

theorem at_slip (w : Deck P a v s) (e : P.Slips a v s) :
    P.lower.cutAt a v = P.point a v := by
  obtain ⟨hp,_,_,he,_⟩ := w.middle e
  obtain ⟨h1,h2⟩ := cutAt_found w.pos hp he
  rcases Nat.eq_or_lt_of_le h2 with f|f
  · exact f
  exact False.elim (w.before h1 f (cutAt_hit h1))

theorem stopped (w : Deck P a v s) (e : P.Slips a v s) :
    P.project a v = P.lower.project a v := by
  have eq := w.at_slip e
  have hv : v < P.lower.n := by rw [w.live.lower_n];exact w.endV
  have he := w.middle e
  have ht := w.ctrl
  apply ((Fall.lower w.live).common.projected a v).eq
  intro r hr
  rw [project_last w.pos w.av hv hr,eq]
  rcases Nat.lt_trichotomy r (P.point a v) with h|h|h
  · rw [if_neg (by omega),w.live.lower_low (Nat.lt_of_lt_of_le h w.point_le),
      ←w.low hr h]
    have aux : ∀ x, sink a v (move a (v-a) x) = x := by
      intro x
      have g := sink_move (a := a) (d := v-a) x
      rw [Nat.add_sub_of_le w.av] at g
      exact g
    rw [aux]
  · subst r
    rw [if_neg (by omega),sink_middle he.2.2.2.1,←ht,←w.positive.root_eq]
    exact he.2.2.1
  rw [if_pos ⟨he.1,h⟩,top_zero (by omega : (P.project a v).top < r)]

theorem outside (w : Deck P a v s) (e : ¬P.Slips a v s) (hr : P.top ≤ r) :
    (P.project a v).p (sink a v P.root) r = sink a v (P.p P.root r) ∧
      ¬Middle a v (P.p P.root r) := by
  rcases Nat.lt_trichotomy P.root v with lt|eq|gt
  · have le : P.root ≤ a := by
      by_cases h1 : a ≤ P.root
      · have := ((w.steady e).2.1 ⟨h1,lt⟩).1;omega
      omega
    have y := Nat.lt_of_lt_of_le (P.lt w.live.pos r) le
    have sx : sink a v P.root = P.root := by unfold sink;split <;> omega
    rw [sx,project_past _ (Nat.lt_of_le_of_lt le w.past),sink_lt y]
    exact ⟨rfl,fun h => Nat.not_le_of_lt y h.1⟩
  · have y := P.lt w.pos r
    rw [eq,sink_at w.av,w.high (Nat.le_trans ((w.steady e).2.2 eq) hr),
      project_past _ w.past,sink_lt y]
    exact ⟨rfl,fun h => Nat.not_le_of_lt y h.1⟩
  exact ⟨w.sink_copy gt w.live.lt r,w.clear gt w.live.lt r⟩

theorem next_clear (w : Deck P a v s) (e : ¬P.Slips a v s) : P.lower.cutAt a v = 0 := by
  apply (cutAt_spec w.pos).mpr
  intro r hr
  rcases Nat.lt_or_ge r P.top with h|h
  · exact w.before hr (by rw [(w.steady e).1];exact h)
  rw [w.live.lower_high h]
  exact (w.outside e h).2

theorem commute (w : Deck P a v s) (e : ¬P.Slips a v s) :
    (P.project a v).lower = P.lower.project a v := by
  have ht := w.ctrl.trans (w.steady e).1
  apply ((Fall.lower w.positive).common.flip.trans ((Fall.lower w.live).common.projected a v)).eq
  intro r hr
  have hv : v < P.lower.n := by rw [w.live.lower_n];exact w.endV
  rw [project_clear w.pos w.av hv (w.next_clear e) hr]
  rcases Nat.lt_or_ge r P.top with h|h
  · rw [w.positive.lower_low (by omega : r < (P.project a v).top),w.live.lower_low h,
      w.sent hr (by have := (w.steady e).1;unfold point at this;split at this <;> omega)]
  rw [w.positive.lower_high (by omega : (P.project a v).top ≤ r),w.live.lower_high h,w.root_low e]
  exact (w.outside e h).1

theorem desc (w : Deck P a v s) : Fall (P.project a v) (P.lower.project a v) := by
  by_cases e : P.Slips a v s
  · rw [w.stopped e];exact .refl _
  rw [←w.commute e]
  exact .lower w.positive

end Deck
end BM.Table
