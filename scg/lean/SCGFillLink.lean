import SCGFill

namespace SCG.Incidence
noncomputable section
open scoped Classical
variable {X Y Z E F H I J : Type}
  {A : Incidence X E} {B : Incidence Y F} {C : Incidence Z H}
  {f : X → Y} {g : Y → Z} {i : I} {j : J}
  {x : X} {y : Y} {p p' : E} {q q' : F}

namespace Model
variable {L : Incidence I E} {e : Group B J} {φ : I → J}
  {r : Model L e.core φ}

theorem fill_link (m : e.Pass) (r : Model L e.core φ) (h : p ∈ L.wire) :
    Joined (B.through (unused e L φ)) (r.fill p) := by
  obtain ⟨a,u⟩ := (r.joined h).some
  refine ⟨⟨a,Or.inl u⟩,?_⟩
  intro P step
  have cell (j : J) (v : r.Visit j p) :
      ∀ x ∈ e.openCell j (r.net p), P x → ∀ y ∈ e.openCell j (r.net p), P y :=
    (v.pass m).go P fun _ d _ f => step _ (v.sub d) _ (v.sub f)
  have main : ∀ x ∈ r.net p, P x → ∀ y ∈ r.net p, P y := by
    apply (r.joined h).go P
    rintro x b y c ⟨j,k,hx,hy⟩ g
    by_cases d : x = y
    · exact d ▸ g
    exact cell j ⟨k,x,b,y,c,hx,hy,d⟩ _ ⟨hx.2,Or.inl b⟩ g _ ⟨hy.2,Or.inl c⟩
  intro x hx g y hy
  have yes : ∀ z ∈ r.net p, P z := by
    rcases hx with b|⟨j,v,k,l⟩
    · exact main _ b g
    obtain ⟨z,b,_,_,s,_⟩ := v.2
    exact main _ b (cell _ v x ⟨k,Or.inr l⟩ g _ ⟨s.2,Or.inl b⟩)
  rcases hy with b|⟨j,v,k,l⟩
  · exact yes _ b
  obtain ⟨z,b,_,_,s,_⟩ := v.2
  exact cell _ v z ⟨s.2,Or.inl b⟩ (yes _ b) y ⟨k,Or.inr l⟩

#print axioms fill_link

end Model

end
end SCG.Incidence
