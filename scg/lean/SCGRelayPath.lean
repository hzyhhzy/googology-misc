import SCGRelayEdge

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
def Expr.role : Expr n → ℕ
  | .root _ => 0
  | .call _ => 1
  | .tone _ => 2
  | .row _ _ => 3
  | .addr _ => 4
  | .height _ => 5
  | .tick _ _ => 6
  | .dummy => 7
  | .atom _ => 8

theorem Expr.role_eq (v : Expr n) : v.role = (v.colour.map (fun z => z.1.val)).getD 8 := by
  cases v <;> rfl

theorem role (l : v.colour = w.colour) : v.role = w.role := by
  rw [v.role_eq,w.role_eq,l]

theorem Edge.change (m : Edge v k w) : v.colour ≠ w.colour := by
  intro h
  have q := role h
  cases m with
  | @left x l =>
    rcases Expr.cases_value (Relay.left x) with ⟨u,t,_⟩|⟨u,t,_⟩ <;> rw [t] at q <;> cases q
  | @value b x l =>
    rcases Expr.cases_value x.arg with ⟨u,t,_⟩|⟨u,t,_⟩ <;> rw [t] at q <;> cases q
  | @tail b x l => cases b <;> cases h
  | plug z k e =>
    generalize t : z.plug (z.pin k) = a at q
    have f := z.allows (z.pin k)
    rw [t] at f
    cases f <;> cases q
  | tick b n => cases b <;> cases h
  | _ => cases q

theorem apart (n : ℕ) : (rules n).Apart :=
  fun _ _ _ e _ x y => Edge.change e ((same x).trans (same y).symm)

abbrev Route (v w : Expr n) := (rules n).Path v w

theorem Edge.no_root (m : Edge v k w) : w.role ≠ 0 := by
  cases m with
  | @left x l =>
    rcases Expr.cases_value (Relay.left x) with ⟨u,t,_⟩|⟨u,t,_⟩ <;> rw [t] <;> intro c <;> cases c
  | @value b x l =>
    rcases Expr.cases_value x.arg with ⟨u,t,_⟩|⟨u,t,_⟩ <;> rw [t] <;> intro c <;> cases c
  | plug z k e =>
    generalize t : z.plug (z.pin k) = a
    have f := z.allows (z.pin k)
    rw [t] at f
    cases f <;> intro c <;> cases c
  | _ => intro c; cases c

theorem Edge.count (g : Edge v k w) : w.val.count ≤ v.val.count := by
  have l := g.small
  change Prod.Lex _ _ (_,_) (_,_) at l
  exact (Prod.lex_def.mp l).elim (fun h => h.le) (fun h => h.1.le)

theorem Edge.root_lt (e : Edge (.root x₀) k w) : w.val.count < x₀.val.count := by
  cases e with
  | head e => exact (head_count _).trans_lt (body_lt e)
  | left e =>
    rw [Expr.val_value]
    exact (kids_count _).trans_lt (body_lt e)
  | right e => exact tail_lt e

theorem Route.count (g : Route v w) : w.val.count ≤ v.val.count := by
  induction g with
  | refl => exact le_rfl
  | cons e _ ih => exact ih.trans (Edge.count e)

theorem Route.root (g : Route v w) (a : w.role = 0) : v = w := by
  induction g with
  | refl => rfl
  | cons e _ ih => exact (Edge.no_root e ((ih a).symm ▸ a)).elim

theorem Route.via (g : Route v w) (m : i ≤ d2)
    (l : ∀ a, v = .root a → i ≤ rootIdx a.val) : Via i v.val w.val := by
  induction g with
  | refl => exact Via.refl ..
  | cons e _ ih =>
    refine (Edge.via e m l).trans (ih ?_)
    rintro a rfl
    exact (Edge.no_root e rfl).elim

theorem Route.base (g : Route (.root x₀) (.call y₀)) :
    y₀.val.count < x₀.val.count ∧ x₀.val ≠ nil ∧ Via (rootIdx x₀.val) x₀.val y₀.val := by
  have t := g.via ((base_level x₀).trans one_two) (by intro _ h; cases h; exact le_rfl)
  cases g with
  | cons h p =>
    have l := (Route.count p).trans_lt (Edge.root_lt h)
    refine ⟨l,?_,t⟩
    exact fun e => by rw [e,count_nil] at l; omega

#print axioms Route.base
#print axioms apart

end
end SCG.Relay
