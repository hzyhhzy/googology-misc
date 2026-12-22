import GM.MarkedRoots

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

def adjoin (𝓕 : Set (Form α β)) : Set (Form α β) :=
  {W | ∃ f ∈ W.base.G.edgeSet, (∀ v, W.base.G.Inc f v → v ∈ W.base.G.roots) ∧
    ∃ B ∈ 𝓕, IsCompletionOf B.base (W.base.deleteEdges {f}) ∧ W.marks = B.marks}

omit [Preorder Ω] in
theorem delete_one (d : Fits (adjoin 𝓕) N R J) :
    ∃ f ∈ R.G.edgeSet, (∀ v, R.G.Inc f v → v ∈ R.G.roots) ∧
      Fits 𝓕 N (R.deleteEdges {f}) J := by
  obtain ⟨W,⟨f,h,u,B,k,y,l⟩,c,a⟩ := d
  rw [l] at a
  exact ⟨f,c.G_eq ▸ h,c.G_eq ▸ u,_,k,y.trans (c.deleteEdges _),a⟩

-- Adapted from GraphMinor/GM20/Section4b.lean (theorem_4_6_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem Rated.adjoin (h : Rated 𝓕) : Rated (Marked.adjoin 𝓕) := by
  refine ⟨theorem_4_6_proof h.static ?_,?_⟩
  · rintro _ ⟨W,⟨f,m,k,B,a,g,_⟩,rfl⟩
    exact ⟨f,m,⟨_,mem_image_of_mem _ a,g⟩,k⟩
  intro j P Ω I _ _ A Y U D N a G M u c
  obtain ⟨k,hk⟩ := h.static.exists_roots_le
  let p i := ∃ s, D.on s i
  let Q (i : Subtype p) := G i.val
  let L (i : Subtype p) := M i.val
  apply Paid.fromCut p _ (fun s i d => ⟨s,d⟩)
  choose f hf v r using fun i : Subtype p => delete_one
    (c i.property.choose i.val i.property.choose_spec)
  have b : ∀ i, (Q i).G.roots.length ≤ k := by
    intro i
    obtain ⟨B,m,z⟩ := (r i).under
    have hr : (Q i).G.roots = B.G.roots := congrArg (·.roots) z.G_eq
    rw [hr]
    exact hk B m
  let H (i : Subtype p) := (Q i).deleteEdges {f i}
  have z : Paid highCharge (D.cut p) (matching A H L) :=
    h.pay (N := N) a H L (fun s i d =>
      ⟨fun _ m => (u s i.val d).1 _ m.1,(u s i.val d).2⟩) (fun _ i _ => r i)
  have y := (Paid.finite a.paid.vis (allOf P (EdgeCode k)) Eq (fun _ => rfl)).product a.paid
  refine (z.product y).rename (f := fun i => (i,edgeCode k (Q i).G.roots (Q i) (f i),
    (Q i).φ (f i))) ?_ ?_
  · exact fun s i d => ⟨d,trivial,(u _ i.val d).1 _ (hf _)⟩
  rintro s i l _ _ ⟨⟨t,w,m⟩,e,g⟩
  have nt : t (f i) = 1 := w _ (fun d => ((r i).sub d).2 rfl)
  refine ⟨t,w,simulated_add_edge (Q := A.roll t (Q i)) (Q' := Q l) (f := f i)
    (f' := f l) (hf _) (hf _) (b i) (b l) (v i) (v l) ?_ ?_ m⟩
  · unfold edgeCode
    rw [Motion.μ,nt,Motion.word_one]
    exact e
  rw [Motion.φ,nt,A.one]
  exact g

#print axioms Rated.adjoin

end Marked

end Halls

end
end SCG.GMT
