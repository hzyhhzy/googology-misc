import SCGRelayZone

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
abbrev Tag := Fin 8 × Bool × Bool
def tag (r : Fin 8) (b : Bool := false) : Tag := (r,b,false)
def baseTag (r : Fin 8) (x : Base n) : Tag := (r,decide (x.val = nil),decide (Thin x.val))

theorem baseTag_eq {r s : Fin 8} {x y : Base n} (e : baseTag r x = baseTag s y) :
    r = s ∧ (x.val = nil ↔ y.val = nil) ∧ (Thin x.val ↔ Thin y.val) := by
  unfold baseTag at e
  obtain ⟨rfl,w⟩ := Prod.mk.inj e
  obtain ⟨g,h⟩ := Prod.mk.inj w
  exact ⟨rfl,decide_eq_decide.mp g,decide_eq_decide.mp h⟩

inductive Expr (n : ℕ) where
  | root (x : Base n)
  | call (x : Base n)
  | tone (h : Hue n)
  | row (b : Bool) (h : Hue n)
  | atom (z : Zone n)
  | addr (a : ℕ × ℕ)
  | height (k : ℕ)
  | tick (b : Bool) (k : ℕ)
  | dummy

namespace Expr

def kind : Expr n → Tag ⊕ Zone n
  | .root x => .inl (baseTag 0 x)
  | .call x => .inl (baseTag 1 x)
  | .tone _ => .inl (tag 2)
  | .row b _ => .inl (tag 3 b)
  | .atom z => .inr z
  | .addr _ => .inl (tag 4)
  | .height _ => .inl (tag 5)
  | .tick b _ => .inl (tag 6 b)
  | .dummy => .inl (tag 7)

def colour (e : Expr n) : Option Tag := e.kind.getLeft?

def val : Expr n → F
  | .root x | .call x => x.val
  | .tone h | .row _ h => h.val
  | .atom z => z.x.val
  | _ => nil

def fuel : Expr n → ℕ
  | .tone _ => 1
  | .addr (a,b) => a+b+1
  | .height k => k+1
  | .tick _ k => k
  | _ => 0

def measure (a : Expr n) := (a.val.count,a.fuel)

def pay : Expr n → Option (Base n)
  | .call x => if x.val = nil then none else some x
  | _ => none

def value (x : Arg n) : Expr n :=
  if e : ∃ y : Base n, y.val = x.val then .call e.choose
  else .atom ((arg_split x).resolve_left e).choose

theorem cases_value (x : Arg n) : (∃ y : Base n, value x = .call y ∧ y.val = x.val) ∨
    ∃ z : Zone n, value x = .atom z ∧ z.x.val = x.val := by
  rw [value]
  split
  · rename_i h
    exact Or.inl ⟨_,rfl,h.choose_spec⟩
  rename_i h
  exact Or.inr ⟨_,rfl,((arg_split x).resolve_left h).choose_spec⟩

@[simp] theorem val_value (x : Arg n) : (value x).val = x.val := by
  rcases cases_value x with ⟨a,e,f⟩|⟨a,e,f⟩ <;> rw [e] <;> exact f

theorem val_atom_ne (z : Zone n) : (atom z).val ≠ nil := by
  change node _ _ _ ≠ nil
  nofun

theorem atom_kind {a : Expr n} {z : Zone n} (e : a.kind = Sum.inr z) : a = .atom z := by
  cases a <;> simp [kind] at e
  rw [e]

theorem same_colour {a b : Expr n} {r s : Tag} (i : a.kind = .inl r) (j : b.kind = .inl s)
    (e : r = s) : a.colour = b.colour := by simp [colour,i,j,e]

#print axioms baseTag_eq
#print axioms val_value
end Expr

end
end SCG.Relay
