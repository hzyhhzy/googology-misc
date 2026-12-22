import GM.MarkedModulo

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

variable {ℒ : Set (RootedHypergraph α β)} {ℳ : Set (Hypergraph α β × Hypergraph α β)}
    {P₀ : UnlabeledPatchwork α β} {Hot : Set β}

variable {G₀ C₀ D₀ : RootedHypergraph α β} {Z₀ : Set α}
  {l : List α} {hl : l.Nodup}

theorem tidy_feasible (Hot : Set β) (h : IsFree P₀)
    (a : C₀.toHypergraph ≤ quotientVertices P₀.G.toHypergraph Z₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) (w : Z₀ ⊆ P₀.G.vertexSet) :
    patchSlash (feasibleGroupings (P₀.restrict (tidy P₀.G Hot hl C₀))) Z₀ =
      feasibleGroupings ((P₀.slash Z₀).restrict C₀) := by
  unfold tidy
  split
  · rename_i u
    have b := u.sub a
    have g : C₀.toHypergraph ≤ (P₀.slash Z₀).G.toHypergraph := a
    have x : Disjoint Z₀ C₀.vertexSet :=
      Set.disjoint_left.mpr fun _ j k => (a.vertexSet_subset k).2 j
    have r : Disjoint Z₀ (feasibleGroupings (P₀.restrict C₀)).verts :=
      x.mono_right (fun _ y => C₀.roots_subset _ y)
    rw [patchSlash_of_disjoint r]
    have f : SameBase (P₀.restrict C₀) ((P₀.slash Z₀).restrict C₀) := by
      refine ⟨rfl,?_,?_,?_⟩
      · rw [Patchwork.restrict_dom b,Patchwork.restrict_dom g]
        rfl
      · intro e he
        rw [Patchwork.restrict_dom b] at he
        change marchSlash (P₀.μ e) Z₀ = P₀.μ e
        apply marchSlash_of_disjoint
        intro v j i
        have m : v ∈ {x | x ∈ P₀.μ e} := j
        rw [P₀.μ_set _ he.1,b.ends_eq e he.2] at m
        exact Set.disjoint_left.mp x i (C₀.vertex_mem_of_inc m)
      intro e he
      rw [Patchwork.restrict_Δ b he,Patchwork.restrict_Δ g he]
      apply patchSlash_of_disjoint
      rw [P₀.Δ_verts e (b.edgeSet_subset he),b.ends_eq _ he]
      exact x.mono_right fun _ y => C₀.vertex_mem_of_inc y
    refine Patch.ext_of rfl ?_
    ext K
    exact ⟨feasible_of_sameBase f rfl,feasible_of_sameBase f.symm rfl⟩
  exact patchSlash_feasibleGroupings h a z w

theorem tidy_inside (Hot : Set β)
    (a : C₀.toHypergraph ≤ quotientVertices G₀.toHypergraph Z₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) {v : α} (k : v ∈ Z₀)
    (m : v ∈ (tidy G₀ Hot hl C₀).vertexSet) : v ∈ (tidy G₀ Hot hl C₀).rootSet := by
  by_cases u : Single G₀ Hot C₀
  · rw [tidy,ite_eq_left u] at m ⊢
    exact u.all ▸ m
  rw [tidy,ite_eq_right u]
  exact (mem_liftRooted_rootSet' a z).mpr (Or.inr k)

theorem tidy_outside (Hot : Set β)
    (a : C₀.toHypergraph ≤ quotientVertices G₀.toHypergraph Z₀)
    (z : ∀ v, v ∈ l ↔ v ∈ Z₀) {v : α} (k : v ∉ Z₀) :
    (v ∈ (tidy G₀ Hot hl C₀).vertexSet ↔ v ∈ C₀.vertexSet) ∧
    (v ∈ (tidy G₀ Hot hl C₀).rootSet ↔ v ∈ C₀.rootSet) := by
  have u := tidy_slash (hl := hl) Hot a z
  have m := congrArg (fun B : RootedHypergraph α β => v ∈ B.vertexSet) u
  have n := congrArg (fun B : RootedHypergraph α β => v ∈ B.rootSet) u
  change (v ∈ (tidy G₀ Hot hl C₀).vertexSet ∧ v ∉ Z₀) = (v ∈ C₀.vertexSet) at m
  change (v ∈ ((tidy G₀ Hot hl C₀).slash Z₀).rootSet) = (v ∈ C₀.rootSet) at n
  rw [mem_slash_rootSet] at n
  simpa only [k,not_false_eq_true,and_true,eq_iff_iff] using And.intro m n

#print axioms tidy_feasible

end Marked

end Halls

end
end SCG.GMT
