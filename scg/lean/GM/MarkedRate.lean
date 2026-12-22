import GM.Marked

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

theorem Form.finite (W : Form α β) : W.marks.Finite :=
  W.base.G.edgeSet_finite.subset W.subset

theorem Leaves.refl (J : Set β) : Leaves J J 0 :=
  ⟨subset_rfl,by simp⟩

theorem Leaves.shrink (d : Leaves L J N) (s : J' ⊆ J) (u : (J \ J').ncard ≤ K)
    (f : L.Finite) : Leaves L J' (N+K) := by
  have w : L \ J' ⊆ (L \ J) ∪ (J \ J') := by
    intro e a
    by_cases x : e ∈ J
    · exact Or.inr ⟨x,a.2⟩
    exact Or.inl ⟨a.1,x⟩
  exact ⟨s.trans d.sub,(Set.ncard_le_ncard w (f.sdiff.union (f.subset d.sub).sdiff)).trans
    ((Set.ncard_union_le ..).trans (Nat.add_le_add d.few u))⟩

theorem Leaves.drop (m : Leaves W.marks J N) (e : β) :
    Leaves W.marks (J \ {e}) (N+1) :=
  m.shrink sdiff_subset ((Set.ncard_le_ncard (t := {e}) (by
    intro i v
    exact not_not.mp fun b => v.2 ⟨v.1,b⟩) (finite_singleton _)).trans (ncard_singleton _).le)
    W.finite

theorem FixedOff.mono (h : FixedOff J t) (w : J ⊆ L) : FixedOff L t :=
  fun _ e => h _ (fun a => e (w a))

omit [Preorder Ω] in
theorem Valid.grow (h : Valid A Y U s R J) (g : P.ext s s') :
    Valid A Y U s' R J :=
  ⟨h.1.grow g,fun _ m => (h.2 _ m).imp fun _ k => U.grow g k⟩

theorem Rated.bridge [WellQuasiOrderedLE Φ] {r : I → I → Prop} (h : Rated 𝓕) (N : ℕ)
    (a : Offer B Z V) (p : I → Patchwork Φ α β → Set β → Prop)
    (enter : ∀ s i, D.on s i → ∃ X L, Fits 𝓕 N X L ∧ Valid B Z V s X L ∧ p i X L)
    (back : ∀ i k X W L J, p i X L → p k W J → matchOn B L X W → r i k) :
    Paid highCharge D r := by
  let C : Family P (Patchwork Φ α β × Set β) :=
    ⟨fun s x => Fits 𝓕 N x.1 x.2 ∧ Valid B Z V s x.1 x.2,
      fun e m => ⟨m.1,m.2.grow e⟩⟩
  have b := h.pay (D := C) (N := N) a Prod.fst Prod.snd
    (fun _ _ m => m.2) (fun _ _ m => m.1)
  apply b.represent (fun i x => p i x.1 x.2)
  · intro s i d
    obtain ⟨X,L,m,u,f⟩ := enter s i d
    exact ⟨⟨X,L⟩,⟨m,u⟩,f⟩
  exact fun _ _ _ _ m u => back _ _ _ _ _ _ m u

theorem Rated.transfer (a : Rated 𝓕) (K : ℕ)
    (h : ∀ W ∈ 𝓗, ∃ B ∈ 𝓕, IsCompletionOf B.base W.base ∧ Leaves B.marks W.marks K) :
    Rated 𝓗 := by
  refine ⟨a.static.completions.mono ?_,?_⟩
  · rintro _ ⟨W,m,rfl⟩
    obtain ⟨B,g,k,_⟩ := h W m
    exact ⟨_,mem_image_of_mem _ g,k⟩
  intro _ _ _ _ _ _ _ _ _ _ N b G M u c
  apply a.pay (N := K+N) b G M u
  intro s i d
  obtain ⟨W,m,o,r⟩ := c _ _ d
  obtain ⟨B,g,k,l⟩ := h W m
  exact ⟨B,g,k.trans o,l.shrink r.sub r.few B.finite⟩

theorem Rated.unite (a : Rated 𝓕) (b : Rated 𝓗) : Rated (𝓕 ∪ 𝓗) := by
  refine ⟨?_,?_⟩
  · unfold covers
    rw [image_union]
    exact a.static.union b.static
  intro j P Ω I _ _ A Y U D N z G M u c
  let V (S : Set (Form _ _)) := D.subset fun i => Fits S N (G i) (M i)
  have h {S} (k : Rated S) : Paid highCharge (V S) (matching A G M) :=
    k.pay (N := N) z G M (fun _ _ d => u _ _ d.1) (fun _ _ d => d.2)
  apply fixed_union (h a) (h b)
  intro s i d
  obtain ⟨W,m|m,f,r⟩ := c _ _ d
  · exact Or.inl ⟨d,W,m,f,r⟩
  exact Or.inr ⟨d,W,m,f,r⟩

#print axioms Rated.bridge
#print axioms Rated.transfer

end Marked

end Halls

end
end SCG.GMT
