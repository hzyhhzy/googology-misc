import HardyGM.FlexWalk

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

theorem slash_length {l : List α} {W : Set α} (u : l.Nodup) (f : W.Finite) :
    l.length ≤ (marchSlash l W).length + W.ncard := by
  have h : l.length ≤ (marchSlash l W ++ f.toFinset.toList).length := by
    refine length_le_of_subset u ?_
    intro y t
    by_cases m : y ∈ W
    · exact List.mem_append_right _ (by simpa using m)
    exact List.mem_append_left _ (mem_marchSlash.mpr ⟨t,m⟩)
  simpa [Set.ncard_eq_toFinset_card _ f] using h

theorem MarchCap.restore (h : MarchCap 𝓕 m) (r : ℕ) :
    MarchCap (fun z => Marked.restore (𝓕 z) r) (m+r) := by
  rintro z B ⟨W,⟨_,f,_,⟨A,t,_,p⟩,_⟩,u⟩ e d
  exact (slash_length (B.base.μ_nodup e d) f).trans
    (Nat.add_le_add (h.same t p.sameBase e d) u)

theorem RootCap.restore (h : RootCap 𝓕 m) (r : ℕ) :
    RootCap (fun z => Marked.restore (𝓕 z) r) (m+r) := by
  rintro z B ⟨W,⟨_,f,_,⟨A,t,_,p⟩,_⟩,u⟩
  have v := h z A t
  rw [← p.G_eq] at v
  exact (slash_length B.base.G.roots_nodup f).trans (Nat.add_le_add v u)

theorem raised_subset (z r : ℕ) : Marked.raised (𝓕 z) r ⊆ Marked.restore (𝓕 z) r :=
  fun _ ⟨W,d,v⟩ => ⟨W,d,v.le⟩

/- Quantitative version of GM.MarkedRaise. Adapted from GraphMinor
   GM XX §4, see ../GM/LICENSE-GraphMinor. -/
theorem Test.restore {θ : ℕ} (h : Test 𝓕 k b F) (cap : MarchCap 𝓕 m) (roots : RootCap 𝓕 m)
    (u : codeCount (m+θ) ≤ k) (l : m+θ+2 ≤ k) :
    Test (fun z => Marked.restore (𝓕 z) θ) k b (repeatFee k F (2*θ+1)) := by
  have hn (n : ℕ) (p : n ≤ θ) :
      Test (fun z => Marked.raised (𝓕 z) n) k b (repeatFee k F (2*n)) := by
    induction n with
    | zero =>
      simp only [Nat.mul_zero,repeatFee]
      refine h.transfer ?_
      rintro z B ⟨W,⟨-,f,_,⟨Q,m,r,c⟩,_⟩,n⟩
      have e : W = ∅ := (Set.ncard_eq_zero f).mp n
      subst W
      exact ⟨Q,m,c.trans (slash_empty _),r⟩
    | succ n ih =>
      have g := ih (by omega)
      let K₀ := m+n
      have hK₀ : RootCap (fun z => Marked.raised (𝓕 z) n) K₀ :=
        fun z _ y => roots.restore n z _ (raised_subset (𝓕 := 𝓕) z n y)
      have hN : MarchCap (fun z => Marked.raised (𝓕 z) n) (m+n) :=
        fun z _ y => cap.restore n z _ (raised_subset (𝓕 := 𝓕) z n y)
      rw [Nat.mul_succ,repeatFee]
      have s : K₀+2 ≤ k := by unfold K₀;omega
      refine (Test.interval (f := fun p z => Marked.plusOne (Marked.raised (𝓕 z) n) p (K₀+1))
        s (fun p _ => g.plusOne hN ((code_mono (by omega)).trans u) p _
          (fun z P w => Nat.succ_le_succ (hK₀.via _ _ w)))).mono ?_
      rintro z B ⟨W,⟨hdom,hW,hsub,⟨P₁,hP₁,r,hc'⟩,a⟩,hc⟩
      let P₂ := B.base
      obtain ⟨v,hvW⟩ : W.Nonempty := by
        rw [← Set.ncard_pos hW, hc]
        omega
      let C : Form α β := ⟨P₂.slash {v},B.marks,B.subset⟩
      have hmem : C ∈ Marked.raised (𝓕 z) n := by
        refine ⟨W \ {v},⟨hdom,hW.subset sdiff_subset,?_,⟨P₁,hP₁,r,?_⟩,?_⟩,?_⟩
        · exact fun x hx ↦ ⟨hsub hx.1,hx.2⟩
        · have e : ({v} : Set α) ∪ W \ {v} = W := by
            rw [Set.union_sdiff_self,Set.union_eq_self_of_subset_left
              (singleton_subset_iff.mpr hvW)]
          have := (slash_slash P₂ {v} (W \ {v})).symm
          rw [e] at this
          exact hc'.trans this
        · exact fun e j x y u => a e j x y.1 u.1
        rw [Set.ncard_sdiff (singleton_subset_iff.mpr hvW) (Set.finite_singleton v),
          hc,Set.ncard_singleton]
        rfl
      have hp : ∃ Q ∈ Marked.raised (𝓕 z) n, Q.marks = B.marks ∧ IsCompletionOf Q.base (P₂.slash {v}) :=
        ⟨C,hmem,rfl,IsCompletionOf.refl _⟩
      have hx := fun e k => a e k v hvW
      have hlen : P₂.G.roots.length ≤ K₀ + 1 := by
        have h₁ := length_le_of_marchSlash P₂.G.roots_nodup v
        have h₂ := hK₀ z C hmem
        exact h₁.trans (Nat.succ_le_succ h₂)
      have hv : v ∈ P₂.G.vertexSet := hsub hvW
      simp only [mem_iUnion, exists_prop]
      by_cases hroot : v ∈ P₂.G.roots
      · obtain ⟨p,hp',hpv⟩ := List.getElem_of_mem hroot
        exact ⟨p,by omega,hdom,v,hv,hp,Or.inl (List.getElem?_eq_some_iff.mpr ⟨hp',hpv⟩),hx⟩
      exact ⟨K₀+1,by omega,hdom,v,hv,hp,Or.inr ⟨rfl,hroot⟩,hx⟩
  refine (Test.interval (f := fun p z => Marked.raised (𝓕 z) p)
    (by omega : θ+1 ≤ k) (fun i p => (hn i (by omega)).increase
      (Nat.mul_le_mul_left 2 (by omega : i ≤ θ)))).mono ?_
  rintro z B ⟨W,d,n⟩
  simp only [mem_iUnion,exists_prop]
  exact ⟨W.ncard,Nat.lt_succ_of_le n,W,d,rfl⟩

#print axioms Test.restore

end Flex
end
end SCG.Hardy
