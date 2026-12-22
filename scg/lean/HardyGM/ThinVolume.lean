import GM.BareTopology
import GraphMinor.GM19.Section8b
import GraphMinor.GM19.LineCut

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Topology Set
namespace ThinVolume
variable {S : Type} [TopologicalSpace S] [T2Space S]
  {Γ : GM19.Painting S}

theorem cover {X Y : Type} (D : Set X) (f : X → Set Y) (d : D.Finite) (k : ℕ)
    (r : ∀ x ∈ D, (f x).ncard ≤ k) :
    (⋃ x : D, f x.val).ncard ≤ k*D.ncard := by
  let := d.fintype
  have q : (⋃ x : D, f x.val).ncard ≤ ∑ x : D, (f x.val).ncard := by
    simpa using ncard_iUnion_le_of_fintype (fun x : D => f x.val)
  refine q.trans ((Finset.sum_le_sum (g := fun _ => k) (fun x _ => r x.val x.property)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm,←Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem rim (hS : IsSurface S) (par : ∀ C : cuffs S, Circle ≃ₜ C.1) :
    (stdFrame par hS).V.ncard ≤ 2*numCuffs S := by
  have d := (cuff_statement S hS).2.1
  let := d.fintype
  have q := ncard_iUnion_le_of_fintype (fun C : cuffs S => {pt₀ par C,pt₁ par C})
  refine q.trans ((Finset.sum_le_sum (g := fun _ => 2) (fun C _ => (ncard_insert_le _ _).trans (by simp))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm,←Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  exact le_rfl

theorem within_three {e : Set S} (h : e ∈ Γ.E) :
    {f | Γ.IsSkEdgeIn f e}.Finite ∧ {f | Γ.IsSkEdgeIn f e}.ncard ≤ 3 := by
  rcases Γ.size_cases h with b|b
  · have q : {f | Γ.IsSkEdgeIn f e} ⊆ {e} := by
      rintro f ⟨_,g|g⟩
      · exact g.2
      have := g.1
      omega
    exact ⟨(finite_singleton _).subset q,(ncard_le_ncard q (finite_singleton _)).trans (by simp)⟩
  obtain ⟨disc,sub,fin⟩ := Γ.isDisc_of_three h b
  obtain ⟨u,v,_⟩ := arcs_of_oArc fin disc.isOArc_discBd sub (by omega)
  have q : {f | Γ.IsSkEdgeIn f e} ⊆ arcComponentsIn (discBd (closure e) \ tilde e) := by
    rintro f ⟨_,g|g⟩
    · have := g.1
      omega
    exact g.2
  exact ⟨u.subset q,(ncard_le_ncard q u).trans (v.trans b).le⟩

theorem pieces_count (Γ : GM19.Painting S) (Δ : Set S → Set S) :
    (pieces Γ Δ).ncard ≤ 4*Γ.E.ncard := by
  have d := Γ.finite_edges
  let : Fintype Γ.E := d.fintype
  let f (e : Set S) := {g | Γ.IsSkEdgeIn g e}
  have a : arcComponentsIn (Γ.skU \ Γ.V) ⊆ ⋃ e : Γ.E, f e.val := by
    intro g h
    obtain ⟨e,w⟩ := Γ.exists_isSkEdgeIn h
    exact mem_iUnion.mpr ⟨⟨e,w.1⟩,w⟩
  have b : (⋃ e : Γ.E, f e.val).Finite :=
    finite_iUnion (fun e => (within_three e.property).1)
  have c := (ncard_le_ncard a b).trans (cover Γ.E f d 3 (fun _ m => (within_three m).2))
  let T := {e ∈ Γ.E | (tilde e).ncard = 3}
  have y : T ⊆ Γ.E := fun _ m => m.1
  have z : (core Δ '' T).ncard ≤ Γ.E.ncard :=
    (ncard_image_le (d.subset y)).trans (ncard_le_ncard y d)
  exact (ncard_union_le ..).trans ((Nat.add_le_add c z).trans (by omega))

end ThinVolume
#print axioms ThinVolume.pieces_count

end
end SCG.Hardy
