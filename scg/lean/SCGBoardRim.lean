import SCGBoard
import SCGSolo
import SCGFlatRim

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type} {T : I → Type} {n : I → ℕ} [∀ i, Size (n i)] {D : Axis I L}
namespace Board
variable {B : Board n T} {i j : I} {l : L}
variable {J : Seam B.fabric D} {u : Set I} {k r : ℕ}

def Plain (B : Board n T) (J : Seam B.fabric D) (i : I) :=
  ∃ (c : List L) (p : List (T i)), c.Nodup ∧ (∀ l, l ∈ c ↔ D.src l = i) ∧
    (B.panel i).Sorted p ∧ (∀ t, t ∈ p) ∧ c.flatMap J.links = p.map (Sigma.mk i)

theorem area_one (J : Seam B.fabric D) (i : I) : J.area {i} = Set.range (B.cell i) := by
  ext ⟨j,v⟩
  constructor
  · intro h
    obtain rfl : j = i := h
    exact ⟨v,rfl⟩
  rintro ⟨x,e⟩
  exact (congrArg Sigma.fst e).symm

variable [Fintype I] [∀ i, Fintype (T i)]

theorem Plain.flat (p : B.Plain J i) : J.Flat {i} := by
  obtain ⟨c,t,nd,w,k,m,e⟩ := p
  refine ⟨c,nd,?_,?_⟩
  · intro l
    rw [w]
    exact ⟨fun g => ⟨g,fun q => D.apart _ ((show _ = i from q).trans g.symm)⟩,And.left⟩
  rw [area_one]
  have z : J.edges c = Panel.tops (B.cell i) t := by
    have h := congrArg (List.map B.fabric.socket) e
    rw [List.map_flatMap,List.map_map] at h
    exact h
  rw [z]
  exact Panel.sheet (B.view _) B.fabric.full k m

theorem enclosure (q : Joined D.Adj u) (p : ∀ i ∈ u, B.Plain J i)
    (bound : ∀ l, D.Front u l → J.w l ≤ k) :
    Nonempty (B.graph.Enclosure (J.area u) k) :=
  (J.flat q (fun i h => (p i h).flat)).enclosure q bound

theorem loss (B : Board n T) (i : I) :
    mass (Set.range (B.cell i) \ Set.range (B.old i)) ≤ Fintype.card (T i) := by
  let f := fun t : T i => B.cell i (Sum.inr t)
  refine (mass.mono (t := f '' Set.univ) ?_).trans ((mass.image_le _ _).trans_eq mass.all)
  rintro _ ⟨⟨x|t,rfl⟩,h⟩
  · exact (h ⟨x,rfl⟩).elim
  exact ⟨t,Set.mem_univ _,rfl⟩

def Cover (B : Board n T) (J : Seam B.fabric D) (k r : ℕ) :=
  ∀ i, (2 * Fintype.card (T i) ≤ k ∧ Fintype.card (T i) ≤ r ∧
          ∀ l, D.src l = i → J.w l ≤ k) ∨
    ∃ u, i ∈ u ∧ Joined D.Adj u ∧ (∀ j ∈ u, B.Plain J j) ∧ (∀ l, D.Front u l → J.w l ≤ k)

theorem Cover.mosaic (p : B.Cover J k r) : Mosaic B.graph D Sigma.fst k r := by
  intro i
  rcases p i with ⟨a,b,c⟩|⟨v,m,j,s,t⟩
  · refine ⟨_,J.area {i},J.around (Joined.single _) rfl (fun _ w => c _ w.1),
      Panel.solo (B.view i) B.fabric.full a,?_⟩
    rw [area_one]
    exact (B.loss i).trans b
  refine ⟨J.area v,J.area v,J.around j m t,enclosure j s t,?_⟩
  simp

theorem Cover.exclude [Nonempty I] {A : Type} (p : B.Cover J k r)
    (M : Drum.Palette A) (a : A) (size : 3*k+5+r < M.M) : ¬(M.control a).Top B.graph :=
  p.mosaic.exclude M a size

#print axioms Cover.exclude
#print axioms enclosure

end Board

end
end SCG.Graph
