import BMProject
/-!
On a row path that first enters a removed copy, all subsequent steps
there can be compressed into a reflexive path at the anchor. When a
high row exits through v it uses the old parent of a.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

def OpenRow (P : Table h) (a v r x : Nat) := Middle a v x → Chain P r x a

namespace Deck

theorem sink_copy (w : Deck P a v s) (hx : v < x) (hx' : x < P.n) (r : Nat) :
    (P.project a v).p (sink a v x) r = sink a v (P.p x r) := by
  have := w.av
  rw [sink_ge w.av (Nat.le_of_lt hx),project_past _ (by rw [project_n];omega),
    ← move_eq_iff (u := a) (d := v-a),move_sink w.av (w.clear hx hx' _),w.copy hx hx']

theorem low_back (w : Deck P a v s) (hx : a < x) (hx' : x ≤ v)
    (hr : Chain P r x a) : Middle a v (P.p x r) :=
  ⟨(hr.next (Nat.ne_of_gt hx)).le,
    Nat.lt_of_lt_of_le (P.lt (Nat.lt_trans w.pos hx) _) hx'⟩

theorem next (w : Deck P a v s) (hx : x < P.n) (e : OpenRow P a v r x) :
    Chain (P.project a v) r (sink a v x) (sink a v (P.p x r)) ∧
    OpenRow P a v r (P.p x r) := by
  rcases Nat.lt_trichotomy x v with lt|eq|gt
  · by_cases le : x ≤ a
    · have low : P.p x r < a := by
        by_cases ex : x = 0
        · rw [ex,zero];exact w.pos
        exact Nat.lt_of_lt_of_le (P.lt (by omega) _) le
      have mid : sink a v x = x := by unfold sink;split <;> omega
      rw [mid,sink_lt low]
      refine ⟨?_,fun d => False.elim (Nat.not_le_of_lt low d.1)⟩
      rw [←project_past P (Nat.lt_of_le_of_lt le w.past)]
      exact .one _ _ _
    have he : Middle a v x := ⟨by omega,lt⟩
    rw [sink_middle he,sink_middle (w.low_back (by omega) (Nat.le_of_lt lt) (e he))]
    exact ⟨.refl _,fun _ => (e he).next (by omega)⟩
  · subst x
    rw [sink_at w.av]
    rcases Nat.lt_or_ge r s with h|h
    · rw [sink_middle (w.low_back w.lt (Nat.le_refl _) (w.back h))]
      exact ⟨.refl _,fun _ => (w.back h).next (Nat.ne_of_gt w.lt)⟩
    have low := P.lt w.pos r
    rw [w.high h,sink_lt low]
    refine ⟨?_,fun d => False.elim (Nat.not_le_of_lt low d.1)⟩
    rw [←project_past P w.past]
    exact .one _ _ _
  refine ⟨?_,fun d => False.elim (w.clear gt hx _ d)⟩
  rw [←w.sink_copy gt hx]
  exact .one _ _ _

theorem map (w : Deck P a v s) (hx : x < P.n) (e : OpenRow P a v r x)
    (c : Chain P r x y) : Chain (P.project a v) r (sink a v x) (sink a v y) := by
  induction c with
  | refl => exact .refl _
  | step _ ih =>
    have d := w.next hx e
    exact d.1.trans (ih (Nat.lt_of_le_of_lt (P.le _ _) hx) d.2)

theorem pred (w : Deck P a v s) :
    (P.project a v).p (P.project a v).n 0 = sink a v (P.p P.n 0) := by
  have := w.endV
  rw [base,base,project_n,sink_ge w.av (by omega : v ≤ P.n-1)]
  omega

theorem valid (w : Deck P a v s) : (P.project a v).Ordinary := by
  intro i hi r
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    by_cases endR : 0 < P.cutAt a v ∧ P.cutAt a v < r+1
    · rw [w.zeroed endR.1 endR.2];exact .zero _ _ _
    rw [w.sent (Nat.succ_pos r) (by omega)]
    have d : (P.project a v).p (P.project a v).n r = sink a v (P.p P.n r) := by
      by_cases e : r = 0
      · rw [e]; exact w.pred
      exact w.sent (by omega) (by omega)
    rw [d]
    apply w.map (P.lt w.live.npos _) _ (w.ordinary _ (Nat.le_refl _) r)
    intro e
    by_cases e0 : r = 0
    · rw [e0,base] at e
      have := w.endV;have := e.2;omega
    exact False.elim (w.fresh (by omega) (by omega) e)
  rw [P.project_past lt,P.project_past lt]
  exact (w.ordinary i (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_of_lt w.short)) r).same
    (fun _ _ h => P.project_past (Nat.lt_of_le_of_lt (Nat.le_trans h (P.le _ _)) lt) _)

end Deck
end BM.Table
