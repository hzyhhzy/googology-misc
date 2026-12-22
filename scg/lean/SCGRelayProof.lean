import SCGRelayLeads

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
variable {R : Expr n → Expr n → Prop}

theorem result (s : (rules n).Sim R) (a : ∀ ⦃x y⦄, R x y → Agree x y)
    {v w : Expr n} (r : R v w) : Result v w := by
  apply Leads.read _ (a r)
  obtain ⟨f,g,u⟩ := s r
  refine ⟨f,g,?_⟩
  intro k d e
  obtain ⟨l,y,z,t,q,b,c⟩ := u e
  exact ⟨l,y,t,b,z,q,result s a c⟩
termination_by (rules n).rank w
decreasing_by exact q.smaller t

abbrev bodyTree (x : Base n) := (rules n).tree (.root x)

theorem read {p : (bodyTree x₀).Pos → (bodyTree y₀).Pos}
    (m : Pattern.Match (kit n) (bodyTree x₀) (bodyTree y₀) p)
    (h : ∀ i, Agree ((bodyTree x₀).label i) ((bodyTree y₀).label (p i))) :
    Compare x₀ y₀ := by
  obtain ⟨s,d,a,y,t,r⟩ := Scheme.model (P := Agree) (a := .root x₀) (b := .root y₀)
    (apart n) (safe (.root x₀) trivial) m h
  have e := result d a r
  cases e with
  | @root _ z u v =>
    have eq := Route.root t rfl
    cases eq
    exact ⟨u,v⟩

theorem call_cases (h : v.pay = some x₀) : v = .call x₀ ∧ x₀.val ≠ nil := by
  cases v <;> simp only [Expr.pay] at h <;> try contradiction
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  exact ⟨rfl,by assumption⟩

theorem call_access (x : Base n) (i : (bodyTree x).Pos) (h : ((bodyTree x).label i).pay = some y₀) :
    Route (.root x) (.call y₀) := by
  have m := (rules n).at_tree (.root x) i
  exact (call_cases h).1 ▸ m

def grammar (n : ℕ) : Grammar (Base n) (kit n) marked where
  mark := mark n
  body := bodyTree
  good x := ((rules n).chart (.root x)).good
  pay := Expr.pay
  thin x := Thin x.val
  rank x := x.val.count
  head x := by
    rw [bodyTree,((rules n).chart (.root x)).head]
    trivial
  clear x := by
    rw [bodyTree,((rules n).chart (.root x)).head]
    rfl
  marked _ _ h := by rw [(call_cases h).1]; trivial
  smaller x i _ h := (call_access x i h).base.1

#print axioms result
#print axioms read
#print axioms grammar

end
end SCG.Relay
