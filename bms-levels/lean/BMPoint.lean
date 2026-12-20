import BMProjectPath
/-!
When the terminal control falls in a deleted copy, one actual
lowering may project to the same column. The quotient control is
the earlier of the cap and the original control.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

def point (P : Table h) (a v : Nat) :=
  if P.cutAt a v = 0 then P.top else P.cutAt a v

def Slips (P : Table h) (a v s : Nat) : Prop :=
  (0 < P.cutAt a v ∧ (P.cutAt a v < P.top ∨ P.p P.n (P.cutAt a v) ≠ a)) ∨
  (P.root = v ∧ P.top < s)

instance : Decidable (P.Slips a v s) := inferInstanceAs
  (Decidable ((0 < P.cutAt a v ∧ (P.cutAt a v < P.top ∨ P.p P.n (P.cutAt a v) ≠ a)) ∨
    (P.root = v ∧ P.top < s)))

namespace Deck

theorem limit (w : Deck P a v s) : P.cutAt a v ≤ P.top := by
  by_cases e : 0 < P.cutAt a v
  · have he := (cutAt_hit e).1
    by_cases h : P.top < P.cutAt a v
    · rw [top_zero h] at he;have := w.pos;omega
    omega
  omega

theorem ctrl (w : Deck P a v s) : (P.project a v).top = P.point a v := by
  apply control_unique
  unfold point
  · right
    by_cases e : P.cutAt a v = 0
    · rw [if_pos e,P.project_clear w.pos w.av w.endV e w.live,←w.live.root_eq]
      have := w.live.pos
      have := w.pos
      unfold sink;split <;> omega
    rw [if_neg e,w.atCut (Nat.pos_of_ne_zero e)]
    exact Nat.ne_of_gt w.pos
  intro r hr
  unfold point at hr
  by_cases e : P.cutAt a v = 0
  · rw [if_pos e] at hr
    rw [P.project_clear w.pos w.av w.endV e (by omega),top_zero hr,sink_lt w.pos]
  rw [if_neg e] at hr
  exact w.zeroed (Nat.pos_of_ne_zero e) hr

theorem point_le (w : Deck P a v s) : P.point a v ≤ P.top := by
  unfold point;split
  · exact Nat.le_refl _
  exact w.limit

theorem point_pos (w : Deck P a v s) : 0 < P.point a v := w.ctrl ▸ w.positive

theorem low (w : Deck P a v s) (hr : 0 < r) (h1 : r < P.point a v) :
    move a (v-a) ((P.project a v).p (P.project a v).n r) = P.p P.n r := by
  unfold point at h1
  exact w.exact hr (by split at h1 <;> omega)

theorem root (w : Deck P a v s) :
    (P.project a v).root = sink a v (P.p P.n (P.point a v)) := by
  rw [w.positive.root_eq,w.ctrl,w.sent w.point_pos (by unfold point;split <;> omega)]

theorem at_v (w : Deck P a v s) (eq : P.root = v) : P.cutAt a v = 0 := by
  have he := w.limit
  by_cases e : 0 < P.cutAt a v
  · have z := (cutAt_hit e).2
    have := w.live.root_le w.ordinary.marked he
    omega
  omega

theorem steady (w : Deck P a v s) (e : ¬P.Slips a v s) :
    P.point a v = P.top ∧ (Middle a v P.root → P.root = a ∧ P.top < s) ∧
    (P.root = v → s ≤ P.top) := by
  unfold Slips at e
  have h1 := w.limit
  have h2 : P.cutAt a v = 0 ∨ P.cutAt a v = P.top := by omega
  refine ⟨by unfold point;split <;> omega,?_,by omega⟩
  intro hm
  have e1 := hm
  rw [w.live.root_eq] at e1
  have z := (cutAt_found w.pos w.live e1).1
  have h3 := (w.cut z).2.1
  have h4 : P.p P.n (P.cutAt a v) = a := by omega
  rw [show P.cutAt a v=P.top by omega,←w.live.root_eq] at h4
  omega

theorem root_low (w : Deck P a v s) (e : ¬P.Slips a v s) :
    (P.project a v).root = sink a v P.root := by
  rw [w.root,(w.steady e).1,←w.live.root_eq]

theorem middle (w : Deck P a v s) (e : P.Slips a v s) :
    0 < P.point a v ∧ P.point a v < s ∧ (P.project a v).root = a ∧
      Middle a v (P.lower.p P.lower.n (P.point a v)) ∧
      Chain P (P.point a v) (P.lower.p P.lower.n (P.point a v)) a := by
  rw [w.root]
  unfold point
  rcases e with ⟨hc,ex⟩|⟨eq,ht⟩
  · obtain ⟨_,hi,_,c⟩ := w.cut hc
    have h := cutAt_hit hc
    rw [if_neg (Nat.ne_of_gt hc),sink_middle h]
    refine ⟨hc,hi,rfl,?_⟩
    rcases Nat.eq_or_lt_of_le w.limit with f|f
    · rw [f] at ex c h ⊢
      rw [w.live.lower_high (Nat.le_refl _),w.live.root_eq]
      have g : a < P.p P.n P.top := by have := h.1;omega
      exact ⟨w.low_back g (Nat.le_of_lt h.2) c,c.next (by omega)⟩
    rw [w.live.lower_low f]
    exact ⟨h,c⟩
  rw [if_pos (w.at_v eq),w.live.lower_high (Nat.le_refl _),←w.live.root_eq,eq,sink_at w.av]
  have c := w.back ht
  exact ⟨w.live,ht,rfl,w.low_back w.lt (Nat.le_refl _) c,c.next (Nat.ne_of_gt w.lt)⟩

end Deck
end BM.Table
