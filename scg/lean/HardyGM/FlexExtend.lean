import HardyGM.FlexMarch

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

/- Quantitative versions of GM.MarkedPoint and GM.MarkedPointPrice.
   Derived from GraphMinor GM XX §4, see ../GM/LICENSE-GraphMinor. -/

theorem Test.extend {N : ℕ} (h : Test 𝓕 k (n+1) F)
    (cap : MarchCap 𝓕 N) (lr : codeCount (N+1) ≤ k) :
    Test (fun z => Marked.extend (𝓕 z)) k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  apply h.ticket h₀ v₀ a d₀ lr
    (fun i S L => ∃ f v, L = M i \ {f} ∧ NewPoint (G i) (N+1) S v {f} ∧ (G i).G.roots = S.G.roots)
  · intro s i d
    obtain ⟨W,⟨B,m,g,f,v,hx⟩,hQ,r⟩ := c s i d
    rw [← g] at r
    let Q := G i
    let P₂ := W.base
    let P₁ := B.base
    let S := P₁.relabel (stepLabel Q P₁ v {f} (N+1))
    have hP₁ : P₁ ∈ covers (𝓕 (z₀ i)) := mem_image_of_mem _ m
    change IsOneVertexExtension P₁ P₂ f v at hx
    change IsCompletionOf P₂ Q at hQ
    have hb : SameBase P₂ Q := hQ.sameBase
    have hends : ∀ e, Q.G.ends e = P₂.G.ends e := fun e ↦ by simp only [Hypergraph.ends, hb.inc_eq]
    have step : NewPoint Q (N+1) S v {f} := by
      refine ⟨?_,fun _ => rfl⟩
      refine
        { v_notMem := hx.v_notMem
          vertexSet_eq := hb.vertexSet_eq.trans hx.vertexSet_eq
          edgeSet_eq := hb.edgeSet_eq.trans hx.edgeSet_eq
          dom_eq := hb.dom_eq.trans hx.dom_eq
          A_subset := singleton_subset_iff.mpr hx.f_mem
          ends_ne := fun e he hef ↦ (hends e).trans (hx.ends_ne e he hef)
          μ_ne := fun e he hef ↦ (hb.μ_eq (hx.dom_eq ▸ he)).trans (hx.μ_ne e he hef)
          Δ_ne := fun e he hef ↦ (hb.Δ_eq (hx.edgeSet_eq ▸ he)).trans (hx.Δ_ne e he hef)
          μ_subset := ?_
          length_le := ?_ }
      · rintro e rfl x hxm
        have hfd : e ∈ Q.dom := by rw [hb.dom_eq, hx.dom_eq]; exact hx.f_mem
        have h₁ : x ∈ {x | x ∈ Q.μ e} := hxm
        rw [Q.μ_set e hfd, hends, hx.ends_f, ← P₁.μ_set e hx.f_mem] at h₁
        rcases h₁ with h₁ | rfl
        · exact List.mem_append_left _ h₁
        · simp
      · rintro e rfl
        have := cap.via (z₀ i) P₁ hP₁ e hx.f_mem
        simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ this
    refine ⟨S,_,⟨B,m,isCompletionOf_relabel _ _,r.drop f⟩,
      step.valid A ⟨(u _ _ d).1,fun _ j => (u _ _ d).2 _ j.1⟩ (Set.disjoint_left.mpr fun _ x y => x.2 y),
      f,v,rfl,step,?_⟩
    change Q.G.roots = _
    rw [hQ.G_eq,hx.roots_eq]
    rfl
  rintro i k S T _ _ ⟨f,v,rfl,b,o⟩ ⟨f',v',rfl,b',o'⟩ ⟨t,m,z⟩
  exact ⟨t,m.mono sdiff_subset,point_back (b.turn A (fun e he => m _ (fun y => y.2 he))) b' o o' z⟩

theorem Test.plusOne {N : ℕ} (h : Test 𝓕 k n F)
    (cap : MarchCap 𝓕 N) (lr : codeCount (N+1) ≤ k) (p K : ℕ)
    (hK : ∀ z, ∀ P ∈ covers (𝓕 z), P.G.roots.length + 1 ≤ K) :
    Test (fun z => Marked.plusOne (𝓕 z) p K) k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  apply h.ticket h₀ v₀ a d₀ lr
    (fun i S L => L = M i ∧ LiftPoint p K (G i) (M i) (N+1) S)
  · intro s i d
    obtain ⟨W,⟨hdom,v,hv,⟨B,m,g,hc⟩,hpos,none⟩,hQ,r⟩ := c s i d
    let Q := G i
    have t : B.base ∈ covers (𝓕 (z₀ i)) := mem_image_of_mem _ m
    have hc' : IsCompletionOf B.base (Q.slash {v}) := hc.trans (hQ.slash _)
    let S := (Q.slash {v}).relabel
      (stepLabel Q (Q.slash {v}) v {e | Q.G.Inc e v} (N+1))
    have dr : Disjoint (M i) {e | Q.G.Inc e v} := by
      refine Set.disjoint_left.mpr fun e b y => none e (r.sub b) ?_
      change Q.G.Inc e v at y
      rw [← hQ.G_eq]
      exact y
    have new : NewPoint Q (N+1) S v {e | Q.G.Inc e v} := by
      refine ⟨vertexStep_slash Q _ (hQ.sameBase.vertexSet_eq ▸ hv)
        (hQ.dom_eq.trans (hdom.trans hQ.sameBase.edgeSet_eq.symm)) ?_,fun _ => rfl⟩
      intro e he
      have hd : e ∈ B.base.dom := by rw [← hc'.dom_eq]; exact he
      have h₂ : (Q.slash {v}).μ e = B.base.μ e := hc'.μ_eq hd
      have h₃ := cap.via (z₀ i) _ t e hd
      rw [← h₂] at h₃
      exact Nat.succ_le_succ h₃
    refine ⟨S,M i,⟨B,m,hc'.trans (isCompletionOf_relabel _ _),by rw [g]; exact r⟩,
      new.valid A (u _ _ d) dr,rfl,v,dr,new,?_,?_,rfl,rfl⟩
    · rw [hQ.G_eq]
      exact hpos
    have h₁ := length_le_of_marchSlash Q.G.roots_nodup v
    have h₂ : (Q.slash {v}).G.roots = B.base.G.roots := congrArg (·.roots) hc'.G_eq
    have h₃ := hK (z₀ i) _ t
    rw [← h₂] at h₃
    exact h₁.trans h₃
  rintro i k S T _ _ ⟨rfl,b⟩ ⟨rfl,b'⟩ ⟨t,m,z⟩
  exact ⟨t,m,(b.turn A m).back b' z⟩

#print axioms Test.extend
#print axioms Test.plusOne

end Flex
end
end SCG.Hardy
