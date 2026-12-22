import SCGZoneRead

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
def Compare (x y : Base n) := rootIdx x.val = rootIdx y.val ∧ x.val ≤ y.val
def Agree (v w : Expr n) :=
  ∀ x y, v.pay = some x → w.pay = some y → (Thin x.val ↔ Thin y.val) → Compare x y

namespace Leads
variable {X Y : Base n} {B : Bool} {p q : ℕ}

theorem root (u : Leads (.root X) (.root Y)) : Compare X Y := by
  obtain ⟨_,e,t⟩ := baseTag_eq (x := X) (y := Y) (r := 0) (s := 0) (Option.some.inj u.colour)
  refine ⟨eq_level t,?_⟩
  by_cases l : X.val = nil
  · rw [l]; exact nil_le
  have r := mt e.mpr l
  exact base_compare l r (eq_level t)
    (u.pair trivial (.head l) (.head r)).tone
    (u.pair trivial (.left l) (.left r)).value
    (u.pair trivial (.right l) (.right r)).call

theorem call (u : Leads (.call X) (.call Y)) (a : Agree (.call X) (.call Y)) :
    X.val ≤ Y.val := by
  obtain ⟨_,e,t⟩ := baseTag_eq (x := X) (y := Y) (r := 1) (s := 1) (Option.some.inj u.colour)
  by_cases l : X.val = nil
  · rw [l]; exact nil_le
  exact (a X Y (if_neg l) (if_neg (mt e.mpr l)) t).2

theorem tone (u : Leads (.tone h) (.tone g)) : h.val ≤ g.val :=
  (u.pair trivial (.row h) (.row g)).row

theorem row (u : Leads (.row b₀ h) (.row B g)) : h.val ≤ g.val := by
  by_cases l : h.val = nil
  · rw [l]; exact nil_le
  have r : g.val ≠ nil := by
    obtain ⟨d,e,_⟩ := u.arm trivial (.value l)
    cases e with | value t => exact t
  exact Hue.compare l r (u.pair trivial (.value l) (.value r)).value
    (u.pair trivial (.tail l) (.tail r)).row

theorem tick (u : Leads (n := n) (.tick b₀ p) (.tick B q)) : p ≤ q := by
  cases p with
  | zero => exact Nat.zero_le _
  | succ p =>
    cases q with
    | zero =>
      obtain ⟨d,e,_⟩ := u.arm trivial (.tick _ _)
      cases e
    | succ q => exact Nat.succ_le_succ (u.pair trivial (.tick ..) (.tick ..)).tick

theorem height (u : Leads (n := n) (.height p) (.height q)) : p ≤ q :=
  (u.pair trivial (.height _) (.height _)).tick

theorem addr {a b : ℕ × ℕ} (u : Leads (n := n) (.addr a) (.addr b)) :
    a.1 ≤ b.1 ∧ a.2 ≤ b.2 :=
  ⟨(u.pair trivial (.first _) (.first _)).tick,(u.pair trivial (.second _) (.second _)).tick⟩

theorem read (u : Leads v w) (a : Agree v w) : Result v w := by
  have e := role u.colour
  cases v <;> cases w <;> try cases e
  · exact .root u.root.1 u.root.2
  · exact .call (u.call a)
  · exact .tone u.tone
  · exact .row u.row
  · exact .atom (Zone.le u)
  · exact .addr u.addr.1 u.addr.2
  · exact .height u.height
  · exact .tick u.tick
  · exact .dummy

#print axioms read
end Leads

end
end SCG.Relay
