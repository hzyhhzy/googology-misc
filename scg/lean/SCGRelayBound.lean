import SCGRelayProof

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
variable {v w d e : Expr n} {x₀ y₀ : Base n} {h g : Hue n} {b₀ : Bool} {Z : Zone n}
variable {z₀ : Base n}

theorem call (x : Base n) (a : (grammar n).Calls x) :
    Route (.root x) (.call ((grammar n).unfold.next x a)) := call_access x a.val a.property.choose_spec

theorem jump (e : (grammar n).unfold.Jump (Thin x₀.val) y₀ z₀)
    (d : Thin x₀.val ↔ Thin y₀.val) :
    rootIdx x₀.val ≤ rootIdx z₀.val ∧ Via (rootIdx x₀.val) y₀.val z₀.val := by
  induction e with
  | refl => exact ⟨(eq_level d).le,Via.refl ..⟩
  | @step c v a h ih =>
    refine ⟨level_le h,ih.2.trans ?_⟩
    exact (call c a).via ((base_level x₀).trans one_two) (by intro x m; cases m; exact ih.1)

theorem skip (r : Compare x₀ z₀) (e : (grammar n).unfold.Jump (Thin x₀.val) y₀ z₀)
    (d : Thin x₀.val ↔ Thin y₀.val) : Compare x₀ y₀ := by
  have h := (jump e d).2
  rw [r.1] at h
  exact ⟨eq_level d,r.2.trans (via_base h)⟩

theorem sound (n : ℕ) : (grammar n).Sound Compare :=
  ⟨fun _ _ _ m h => read m h,fun _ _ _ r e d => skip r e d⟩

def unpack (x : Slice n) : Base n :=
  ⟨x.val.val,⟨x.val.property.1,x.property⟩,x.val.property.2.mono (Three.min _)⟩

theorem thin (x : Slice n) : (grammar n).thin (unpack x) := by
  have h := x.val.property.2
  change Thin x.val.val
  generalize e : x.val.val = y at h ⊢
  cases y with
  | nil => rfl
  | node i a t => exact le_antisymm h.1 (Three.min _)

theorem graphs : SliceRealization subcubic := by
  intro n
  obtain ⟨f,h⟩ := (sound n).graphs
  exact ⟨f ∘ unpack,fun x y l => (h _ _ (thin x) (thin y) l).2⟩

theorem simpleGraphs : SliceRealization simple := by
  intro n
  obtain ⟨f,h⟩ := graphs n
  exact ⟨stars ∘ f,fun x y l => h x y (reflects_stars _ _ l)⟩

theorem lower [IsWellFounded _ (Next subcubic)] : bmsOrdinal ≤ mot subcubic :=
  graphs.lower

theorem simple_lower [IsWellFounded _ (Next simple)] : Buchholz.candidate ≤ mot simple :=
  bms_eq_psi.symm.le.trans simpleGraphs.lower

#print axioms jump
#print axioms sound
#print axioms graphs
#print axioms simpleGraphs
#print axioms lower
#print axioms simple_lower

end
end SCG.Relay
