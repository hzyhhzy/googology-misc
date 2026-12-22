import SCGRelayPath

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
open Expr (value)
inductive Result : Expr n → Expr n → Prop
  | root {x y : Base n} : rootIdx x.val = rootIdx y.val → x.val ≤ y.val → Result (.root x) (.root y)
  | call {x y : Base n} : x.val ≤ y.val → Result (.call x) (.call y)
  | tone {h g : Hue n} : h.val ≤ g.val → Result (.tone h) (.tone g)
  | row {b c : Bool} {h g : Hue n} : h.val ≤ g.val → Result (.row b h) (.row c g)
  | atom {x y : Zone n} : x.x.val ≤ y.x.val → Result (.atom x) (.atom y)
  | addr {a b : ℕ × ℕ} : a.1 ≤ b.1 → a.2 ≤ b.2 → Result (.addr a) (.addr b)
  | height {p q : ℕ} : p ≤ q → Result (.height p) (.height q)
  | tick {p q : ℕ} {b c : Bool} : p ≤ q → Result (.tick b p) (.tick c q)
  | dummy : Result .dummy .dummy

def Tracks (v w : Expr n) := ∃ d, Route w d ∧ Result v d

namespace Route

theorem call (a : Route (.call x₀) v) : v = .call x₀ := by
  cases a with
  | refl => rfl
  | cons e => cases e

theorem dummy (a : Route .dummy v) : v = .dummy := by
  cases a with
  | refl => rfl
  | cons e => cases e

theorem tick (a : Route (.tick b₀ k) v) :
    ∃ c p, v = .tick c p ∧ p ≤ k := by
  induction k generalizing b₀ with
  | zero =>
    cases a with
    | refl => exact ⟨_,_,rfl,le_rfl⟩
    | cons e => cases e
  | succ k ih =>
    cases a with
    | refl => exact ⟨_,_,rfl,le_rfl⟩
    | cons e f =>
      cases e
      obtain ⟨c,p,g,t⟩ := ih f
      exact ⟨_,_,g,t.trans (Nat.le_succ _)⟩

theorem height (a : Route (.height k) v) : v = .height k ∨ ∃ b p, v = .tick b p := by
  cases a with
  | refl => exact Or.inl rfl
  | cons e f =>
    cases e
    obtain ⟨b,p,g,_⟩ := tick f
    exact Or.inr ⟨_,_,g⟩

theorem addr {w : ℕ × ℕ} (a : Route (.addr w) v) : v = .addr w ∨ ∃ b p, v = .tick b p := by
  cases a with
  | refl => exact Or.inl rfl
  | cons e f =>
    cases e <;> obtain ⟨b,p,g,_⟩ := tick f <;> exact Or.inr ⟨_,_,g⟩

end Route
namespace Tracks
variable {c : Bool} {q : ℕ}

theorem call (a : Tracks (.call x₀) (.call y₀)) : x₀.val ≤ y₀.val := by
  obtain ⟨d,l,w⟩ := a
  obtain rfl := l.call
  cases w with | call g => exact g

theorem tone (a : Tracks (.tone h) (.tone g)) : h.val ≤ g.val := by
  obtain ⟨d,l,w⟩ := a
  cases w with
  | tone e => exact e.trans (Hue.via (h := g) (l.via le_rfl (by intro _ h; cases h)))

theorem row (a : Tracks (.row b₀ h) (.row c g)) : h.val ≤ g.val := by
  obtain ⟨d,l,w⟩ := a
  cases w with
  | row e => exact e.trans (Hue.via (h := g) (l.via le_rfl (by intro _ h; cases h)))

theorem tick (a : Tracks (n := n) (.tick b₀ k) (.tick c q)) : k ≤ q := by
  obtain ⟨d,l,w⟩ := a
  obtain ⟨_,_,rfl,e⟩ := l.tick
  cases w with | tick g => exact g.trans e

theorem height (a : Tracks (n := n) (.height k) (.height q)) : k ≤ q := by
  obtain ⟨d,l,w⟩ := a
  rcases l.height with rfl|⟨_,_,rfl⟩
  · cases w with | height g => exact g
  cases w

theorem value {x y : Arg n} (a : Tracks (value x) (value y)) : x.val ≤ y.val := by
  obtain ⟨d,l,w⟩ := a
  rcases Expr.cases_value y with ⟨u,e,t⟩|⟨z,e,t⟩
  · rw [e] at l
    obtain rfl := l.call
    rcases Expr.cases_value x with ⟨v,m,r⟩|⟨v,m,r⟩ <;> rw [m] at w
    · cases w with | call g => exact r.ge.trans (g.trans t.le)
    cases w
  rw [e] at l
  rcases Expr.cases_value x with ⟨v,m,r⟩|⟨v,m,r⟩
  · exact r.ge.trans ((z.least v).le.trans t.le)
  rw [m] at w
  cases w with
  | @atom _ g h =>
    have u : Via ↑g.x.q z.x.val g.x.val := by
      rw [g.two]
      exact l.via le_rfl (by intro _ h; cases h)
    exact r.ge.trans (h.trans ((u.le z.x.normal).trans t.le))

#print axioms value
#print axioms row
end Tracks

end
end SCG.Relay
