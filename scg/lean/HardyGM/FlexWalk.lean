import HardyGM.FlexExtend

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

theorem MarchCap.extend (p : MarchCap 𝓕 m) :
    MarchCap (fun z => Marked.extend (𝓕 z)) (m+1) := by
  rintro z W ⟨B,g,_,f,v,u⟩ e l
  have t : e ∈ B.base.dom := u.dom_eq ▸ l
  by_cases k : e = f
  · subst e
    apply le_trans (b := (B.base.μ f ++ [v]).length)
    · refine length_le_of_subset (W.base.μ_nodup _ l) ?_
      intro x r
      have h : x ∈ {x | x ∈ W.base.μ f} := r
      rw [W.base.μ_set f l,u.ends_f,← B.base.μ_set f t] at h
      rcases h with y|rfl
      · exact List.mem_append_left _ y
      simp
    simpa using Nat.succ_le_succ (p z B g f t)
  rw [u.μ_ne e t k]
  exact Nat.le_succ_of_le (p z B g e t)

theorem MarchCap.walk (p : MarchCap 𝓕 m) (i : ℕ) :
    MarchCap (fun z => Marked.walk (𝓕 z) i) (m+i) := by
  induction i with
  | zero =>
    rintro z W ⟨B,t,_,r⟩ e l
    exact p.same t r.sameBase e l
  | succ i ih => exact ih.extend

theorem chain_reduction (𝓕 : ℕ → Set (Form α β)) (r : ℕ) (z : ℕ) :
    ∀ W ∈ Marked.chains (𝓕 z) r,
      ∃ B ∈ ⋃ i, ⋃ _ : i < r+1, Marked.walk (𝓕 z) i,
        IsCompletionOf B.base W.base ∧ B.marks = W.marks := by
  rintro W ⟨B,m,p,Q,⟨s,k,l,⟨_,rfl,r⟩,rfl,y⟩,d⟩
  have e : ∀ i ≤ k, ∃ U ∈ Marked.walk (𝓕 z) i, U.base = s i ∧ U.marks = B.marks := by
    intro i hi
    induction i with
    | zero =>
      have t : B.marks ⊆ (s 0).G.edgeSet := by rw [r.G_eq]; exact B.subset
      exact ⟨⟨s 0,B.marks,t⟩,⟨B,m,rfl,r⟩,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨U,b,x,v⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨f,w,a⟩ := y i hi
      have t : U.marks ⊆ (s (i+1)).G.edgeSet := by rw [a.edgeSet_eq,← x]; exact U.subset
      exact ⟨⟨s (i+1),U.marks,t⟩,⟨U,b,rfl,f,w,show IsOneVertexExtension U.base _ _ _ from x ▸ a⟩,rfl,v⟩
  obtain ⟨U,g,t,o⟩ := e k le_rfl
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨U,⟨k,Nat.lt_succ_of_le l,g⟩,?_,?_⟩
  · rw [t]
    exact d
  rw [o,p]

theorem Test.chains (h : Test 𝓕 k (n+r) F) (cap : MarchCap 𝓕 m)
    (v : codeCount (m+r) ≤ k) (q : r+1 ≤ k) :
    Test (fun z => Marked.chains (𝓕 z) r) k n (repeatFee k F (r+1)) := by
  have all : ∀ i ≤ r, Test (fun z => Marked.walk (𝓕 z) i)
      k (n+(r-i)) (repeatFee k F i) := by
    intro i le
    induction i with
    | zero =>
      refine h.transfer ?_
      rintro z W ⟨B,g,t,y⟩
      exact ⟨B,g,y,t⟩
    | succ i ih =>
      have s := ih (by omega)
      rw [show n+(r-i) = n+(r-(i+1))+1 by omega] at s
      exact s.extend (cap.walk i) ((code_mono (by omega)).trans v)
  exact (Test.interval (f := fun i z => Marked.walk (𝓕 z) i) q
    (fun i b => ((all i (Nat.le_of_lt_succ b)).fewer (Nat.le_add_right n _)).increase
      (Nat.le_of_lt_succ b))).transfer (chain_reduction 𝓕 r)

theorem MarchCap.chains (p : MarchCap 𝓕 m) (r : ℕ) :
    MarchCap (fun z => Marked.chains (𝓕 z) r) (m+r) := by
  intro z W g e d
  obtain ⟨B,t,u,_⟩ := chain_reduction 𝓕 r z W g
  simp only [mem_iUnion,exists_prop] at t
  obtain ⟨i,b,v⟩ := t
  exact ((p.walk i).same (u := z) v u.sameBase e d).trans
    (Nat.add_le_add_left (Nat.le_of_lt_succ b) _)

#print axioms Test.chains
#print axioms MarchCap.chains

end Flex
end
end SCG.Hardy
