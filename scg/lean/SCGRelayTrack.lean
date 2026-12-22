import SCGRelayResult

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
structure Leads (v w : Expr n) : Prop where
  localMap : ∃ f : points n v → points n w, Nonempty (Routing ((kit n).part v) ((kit n).part w) f) ∧
    ∀ ⦃k d⦄, Edge v k d → ∃ l e, Edge w l e ∧ f ((kit n).pin v k) = (kit n).pin w l ∧ Tracks d e

theorem Leads.colour (g : Leads v w) : v.colour = w.colour := by
  obtain ⟨f,h,_⟩ := g.localMap
  exact same ⟨f,h⟩

theorem Leads.arm (g : Leads v w) (h : marked v) (e : Edge v k d) :
    ∃ y, Edge w k y ∧ Tracks d y := by
  obtain ⟨f,⟨r⟩,u⟩ := g.localMap
  obtain ⟨l,y,s,m,t⟩ := u e
  obtain rfl : l = k := pins h r e.openAt s.openAt m
  exact ⟨_,s,t⟩

theorem Leads.pair (g : Leads v w) (h : marked v) (m : Edge v k d)
    (t : Edge w k e) : Tracks d e := by
  obtain ⟨y,z,s⟩ := g.arm h m
  exact z.unique t ▸ s

namespace Zone
variable {z u : Zone n} {s : z.Point} {p : z.Pt} {r : ℕ × ℕ}

theorem no_tick (h : Allows s v) (g : Result v (.tick b₀ k)) : False := by
  cases g
  cases h

theorem address (h : Allows s v) (g : Tracks v (.addr r)) :
    ∃ a : ℕ × ℕ, v = .addr a ∧ a.1 ≤ r.1 ∧ a.2 ≤ r.2 := by
  obtain ⟨d,l,q⟩ := g
  rcases l.addr with rfl|⟨b,k,rfl⟩
  · cases q with | addr m n => exact ⟨_,rfl,m,n⟩
  exact (no_tick h q).elim

theorem no_addr (s : z.Point) (x : Extra s) (r : ℕ × ℕ) : send s x ≠ .addr r := by
  cases x <;> rw [send] <;> split_ifs <;> exact nofun

theorem pure {x : Space s} (e : z.plug (z.D.cell s x) = .addr r) :
    (z.D.stamp s).Address x = r := by
  by_cases h : x ∈ (z.D.stamp s).carry
  · obtain ⟨t,rfl⟩ := h
    exact (no_addr s t _ ((plug_pay s t).symm.trans e)).elim
  exact Expr.addr.inj ((plug_plain h).symm.trans e)

theorem upper_bound (a : Allows s v) (g : Tracks (.tone h) v) :
    h.val ≤ s.1.tier.colour := by
  cases a with
  | bound _ _ m => exact g.tone.trans m
  | first =>
    obtain ⟨d,l,q⟩ := g
    rcases l.addr with rfl|⟨_,_,rfl⟩ <;> cases q
  | none =>
    obtain ⟨d,l,q⟩ := g
    rw [l.dummy] at q
    cases q
  | peak =>
    obtain ⟨d,l,q⟩ := g
    rcases l.height with rfl|⟨_,_,rfl⟩ <;> cases q
  | var =>
    obtain ⟨d,l,q⟩ := g
    rw [l.call] at q
    cases q

def Arms (z u : Zone n) (f : z.Pt → u.Pt) :=
  ∀ p, z.Active p → Tracks (z.plug p) (u.plug (f p))

theorem arms (l : Leads (.atom z) (.atom u)) :
    ∃ f, Nonempty (Routing z.D.graph u.D.graph f) ∧ z.Arms u f := by
  obtain ⟨f,h,g⟩ := l.localMap
  refine ⟨f,h,?_⟩
  intro p v
  obtain ⟨k,d,e,s,t⟩ := g (.plug z (z.code p) (open_code v))
  cases e
  change f (z.pin (z.code p)) = u.pin k at s
  rw [pin_code v] at s t
  rw [s]
  exact t

#print axioms upper_bound
#print axioms arms
end Zone

end
end SCG.Relay
