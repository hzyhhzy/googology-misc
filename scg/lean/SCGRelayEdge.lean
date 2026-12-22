import SCGZonePlug
import SCGSchemeSize

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
open Expr (value)

inductive Edge : Expr n → ℕ → Expr n → Prop
  | head {x : Base n} (e : x.val ≠ nil) : Edge (.root x) 0 (.tone (tone x))
  | left {x : Base n} (e : x.val ≠ nil) : Edge (.root x) 1 (value (Relay.left x))
  | right {x : Base n} (e : x.val ≠ nil) : Edge (.root x) 2 (.call (Relay.right x))
  | row (h : Hue n) : Edge (.tone h) 0 (.row false h)
  | value {b : Bool} {h : Hue n} (e : h.val ≠ nil) :
      Edge (.row b h) 0 (Expr.value h.arg)
  | tail {b : Bool} {h : Hue n} (e : h.val ≠ nil) :
      Edge (.row b h) 1 (.row (!b) h.rest)
  | plug (z : Zone n) (k : ℕ) (e : z.openAt k) :
      Edge (.atom z) k (z.plug (z.pin k))
  | first (r : ℕ × ℕ) : Edge (.addr r) 0 (.tick false r.1)
  | second (r : ℕ × ℕ) : Edge (.addr r) 1 (.tick false r.2)
  | height (k : ℕ) : Edge (.height k) 0 (.tick false k)
  | tick (b : Bool) (k : ℕ) : Edge (.tick b (k+1)) 0 (.tick (!b) k)

theorem Zone.Allows.sub {s : Z.Point} (h : Zone.Allows s v) : Z.Sub v.val := by
  have u : Z.Sub nil := by
    refine ⟨plain_nil _,?_,fun _ _ => Via.nil⟩
    rw [High.val,count_node,count_nil]
    omega
  cases h with
  | first | peak | none => exact u
  | var _ g | bound _ g => exact g

namespace Edge

theorem unique (a : Edge v k w) (b : Edge v k d) : w = d := by
  cases a <;> cases b <;> rfl

theorem openAt (a : Edge v k w) : (kit n).openAt v k := by
  cases a with
  | plug _ _ e => exact e
  | _ => exact ctrl (by trivial) (by decide)

theorem small (a : Edge v k w) : Prod.Lex (· < ·) (· < ·) w.measure v.measure := by
  cases a with
  | head e => exact .left _ _ ((head_count _).trans_lt (body_lt e))
  | left e =>
    apply Prod.Lex.left
    rw [Expr.val_value]
    exact (kids_count _).trans_lt (body_lt e)
  | right e => exact .left _ _ (tail_lt e)
  | row => exact .right _ (by decide : 0 < 1)
  | value e =>
    apply Prod.Lex.left
    rw [Expr.val_value]
    exact body_lt e
  | tail e => exact .left _ _ (tail_lt e)
  | plug z k _ => exact .left _ _ (z.allows (z.pin k)).sub.less
  | first r | second r => apply Prod.Lex.right; simp [Expr.fuel]
  | height k | tick _ k => exact .right _ (Nat.lt_succ_self _)

theorem via (e : Edge v k w) (m : i ≤ d2)
    (l : ∀ a, v = .root a → i ≤ rootIdx a.val) : Via i v.val w.val := by
  cases e with
  | head => exact (via_body (l _ rfl)).trans (Via.high _ _ _)
  | left =>
    rw [Expr.val_value]
    exact (via_body (l _ rfl)).trans (Via.low _ _ _)
  | right => exact via_tail _ _
  | row => exact Via.refl _ _
  | @value b h e =>
    rw [Expr.val_value]
    exact via_body (x := h.val) (by rw [h.head_hi e]; exact le_top)
  | tail => exact via_tail _ _
  | plug z k _ => exact (z.allows (z.pin k)).sub.via i m
  | first | second | height | tick => exact Via.nil

end Edge

def recipe (n : ℕ) : Scheme.Recipe (kit n) :=
  ⟨Edge,Expr.measure,Edge.small,Edge.openAt,Edge.unique⟩
abbrev rules (n : ℕ) := (recipe n).scheme

#print axioms rules
#print axioms Edge.via

end
end SCG.Relay
