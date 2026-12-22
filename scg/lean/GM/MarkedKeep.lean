import GM.MarkedPlan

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

variable {u : RootedHypergraph α β → β} {f : β → β} {C₀ D₀ : RootedHypergraph α β}

def kept (ℒ : Set (RootedHypergraph α β)) (W : Form α β) (u : RootedHypergraph α β → β) :=
  {C ∈ ℒ | u C ∉ W.marks}

theorem retain {Λ : Type} [LinearOrder Λ] {lam : Hypergraph α β × Hypergraph α β → Λ}
    {G : RootedHypergraph α β} {𝒯 : Set (Hypergraph α β × Hypergraph α β)}
    (h : Isolates G.toHypergraph lam θ 𝒯 (rootedLocationToLocation G ℒ)) :
    Isolates G.toHypergraph lam θ 𝒯 (rootedLocationToLocation G (kept ℒ W u)) := by
  have sub : rootedLocationToLocation G (kept ℒ W u) ⊆ rootedLocationToLocation G ℒ :=
    image_mono (fun _ r => r.1)
  have r : IsLocation G.toHypergraph (rootedLocationToLocation G (kept ℒ W u)) :=
    ⟨fun _ m => h.isLocation.isSeparation (sub m),
      fun _ m _ n => h.isLocation.left_le_right (sub m) (sub n)⟩
  have p : 1 ≤ θ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h.locationOrder_lt)
  exact ⟨r,sub.trans h.subset,(locationOrder_lt_iff r p).mpr (fun _ m => h.order_lt (sub m)),
    fun _ _ m => h.order_lt (sub m),fun _ _ m => h.distinction_le (sub m)⟩

namespace Plan
variable (d : Plan H Hot ℒ W u f t)
include d
omit [Preorder Ω]

theorem location : IsRootedLocation H.G (kept ℒ W u) :=
  ⟨fun _ m => d.toRecord.loc.isComplemented m.1,
    fun _ m _ n g => d.toRecord.loc.le_complement m.1 n.1 g⟩

theorem vertices : W.base.G.vertexSet = (rootedLocationCore H.G (kept ℒ W u)).vertexSet := by
  rw [d.heart.vertexSet_eq]
  change (rootedLocationCore H.G ℒ).vertexSet = _
  ext v
  rw [mem_core_iff,mem_core_iff]
  constructor
  · exact fun q => ⟨q.1,fun _ m => q.2 _ m.1⟩
  rintro ⟨a,b⟩
  refine ⟨a,?_⟩
  intro C m r
  by_cases h : u C ∈ W.marks
  · exact (d.original C m h).all ▸ r
  exact b _ ⟨m,h⟩ r

theorem tagged (m : e ∈ W.marks) :
    ∃ C ∈ ℒ, u C = e ∧ AsEdge H Hot C (f e) := by
  obtain ⟨C,j,rfl,_⟩ := d.marks _ m
  exact ⟨C,j,rfl,d.original _ j m⟩

theorem core : (rootedLocationCore H.G (kept ℒ W u)).edgeSet = f '' W.marks := by
  ext e
  rw [mem_core_edgeSet]
  constructor
  · rintro ⟨a,y⟩
    obtain ⟨C,m,k⟩ := d.fine.2 e a
    have g : u C ∈ W.marks := not_not.mp fun h => y C ⟨m,h⟩ k
    rw [(d.original _ m g).one] at k
    exact ⟨_,g,(mem_singleton_iff.mp k).symm⟩
  rintro ⟨g,h,rfl⟩
  obtain ⟨C,m,rfl,q⟩ := d.tagged h
  have v : f (u C) ∈ C.edgeSet := q.one ▸ mem_singleton _
  refine ⟨(d.toRecord.loc.isComplemented m).le.edgeSet_subset v,?_⟩
  rintro D ⟨a,b⟩
  exact ((d.toRecord.loc.le_complement m a (fun y => b (y ▸ h))).edgeSet_subset v).2

theorem mem (m : C₀ ∈ ℒ) : u C₀ ∈ W.base.G.edgeSet := by
  rw [d.heart.edgeSet_eq_image d.fine]
  exact mem_image_of_mem _ m

theorem edges : f '' W.base.G.edgeSet = (rootedLocationCore H.G (kept ℒ W u)).edgeSet ∪
    (f ∘ u) '' kept ℒ W u := by
  rw [d.core]
  apply subset_antisymm
  · rw [d.heart.edgeSet_eq_image d.fine]
    rintro _ ⟨_,⟨C,m,rfl⟩,rfl⟩
    by_cases h : u C ∈ W.marks
    · exact Or.inl (mem_image_of_mem _ h)
    exact Or.inr ⟨C,⟨m,h⟩,rfl⟩
  rintro _ (⟨e,k,rfl⟩|⟨C,m,rfl⟩)
  · exact mem_image_of_mem _ (W.subset k)
  exact ⟨_,d.mem m.1,rfl⟩

end Plan

#print axioms Plan.core
#print axioms retain

end Marked

end Halls

end
end SCG.GMT
