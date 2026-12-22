import HardyGM.FlexTicket
import HardyGM.FlexAdd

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

def MarchCap (𝓕 : ℕ → Set (Form α β)) (N : ℕ) :=
  ∀ z, ∀ W ∈ 𝓕 z, ∀ e ∈ W.base.dom, (W.base.μ e).length ≤ N

def RootCap (𝓕 : ℕ → Set (Form α β)) (N : ℕ) :=
  ∀ z, ∀ W ∈ 𝓕 z, W.base.G.roots.length ≤ N

theorem MarchCap.same (h : MarchCap 𝓕 m) {u : ℕ} {W : Form α β} {R : Patchwork Ω α β}
    (b : W ∈ 𝓕 u) (s : SameBase W.base R) (e : β) (a : e ∈ R.dom) :
    (R.μ e).length ≤ m := by
  have v : e ∈ W.base.dom := s.dom_eq ▸ a
  rw [s.μ_eq v]
  exact h u W b e v

theorem MarchCap.via (h : MarchCap 𝓕 m) (z : ℕ) (R : UnlabeledPatchwork α β)
    (b : R ∈ covers (𝓕 z)) (e : β) (d : e ∈ R.dom) :
    (R.μ e).length ≤ m := by
  obtain ⟨W,y,rfl⟩ := b
  exact h z W y e d

theorem RootCap.via (h : RootCap 𝓕 m) (z : ℕ) (R : UnlabeledPatchwork α β)
    (b : R ∈ covers (𝓕 z)) : R.G.roots.length ≤ m := by
  obtain ⟨W,y,rfl⟩ := b
  exact h z W y

theorem Test.roots (h : Test 𝓕 k (n+r) F) (a : ∀ z, ∀ W ∈ 𝓕 z, IsActive W.base)
    (cap : MarchCap 𝓕 m) (w : m ≤ k) (q : r+1 ≤ k) :
    Test (fun z => changeRoots (𝓕 z) r) k n (repeatFee k F (2*r+1)) := by
  have all : ∀ i ≤ r, Test (fun z => Marked.rooted (𝓕 z) i)
      k (n+(r-i)) (repeatFee k F (2*i)) := by
    intro i le
    induction i with
    | zero =>
      simp only [Nat.sub_zero,Nat.mul_zero,repeatFee]
      refine h.clear.mono ?_
      rintro _ W ⟨g,t⟩
      exact ⟨List.length_eq_zero_iff.mp g,t⟩
    | succ i ih =>
      rw [Nat.mul_succ,repeatFee]
      have s := ih (by omega)
      rw [show n+(r-i) = n+(r-(i+1))+1 by omega] at s
      refine (Test.interval (f := fun p z => Marked.add (Marked.rooted (𝓕 z) i) p) w
        (fun p _ => s.add p)).mono ?_
      rintro z W ⟨g,B,m,b,l⟩
      obtain ⟨r,v,e⟩ : ∃ r v, W.base.G.roots = r ++ [v] := by
        rcases List.eq_nil_or_concat W.base.G.roots with h|⟨r,v,p⟩
        · simp [h] at g
        exact ⟨r,v,by simpa using p⟩
      have n : r.Nodup := by
        have p := W.base.G.roots_nodup
        rw [e] at p
        exact (List.nodup_append.mp p).1
      have y : ∀ w ∈ r, w ∈ W.base.G.vertexSet :=
        fun w h => W.base.G.roots_subset w (by simp [e,h])
      let T : Form α β := ⟨W.base.reroot r n y,W.marks,W.subset⟩
      have q : SameBase W.base T.base := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      have t : T ∈ Marked.rooted (𝓕 z) i := by
        refine ⟨?_,B,m,b.trans q,l⟩
        change r.length = i
        simpa [e] using g
      obtain ⟨f,p,hf⟩ := same_active b (a z _ m) v (W.base.G.roots_subset v (by simp [e]))
      have u : v ∈ T.base.μ f := by
        change v ∈ {x | x ∈ T.base.μ f}
        rw [T.base.μ_set f p]
        exact hf
      obtain ⟨i,hi,hr⟩ := List.getElem_of_mem u
      have r₀ : i < _ := hi.trans_le (MarchCap.same cap m (b.trans q) f p)
      simp only [mem_iUnion,exists_prop]
      exact ⟨i,r₀,T,t,q.symm,rfl,v,f,e,p,List.getElem?_eq_some_iff.mpr ⟨hi,hr⟩⟩
  refine (Test.interval (f := fun i z => Marked.rooted (𝓕 z) i) q
    (fun i b => ((all i (Nat.le_of_lt_succ b)).fewer (Nat.le_add_right n _)).increase
      (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ b)))).mono ?_
  rintro z W ⟨g,u⟩
  simp only [mem_iUnion,exists_prop]
  exact ⟨_,Nat.lt_succ_of_le g,rfl,u⟩

#print axioms Test.roots

end Flex
end
end SCG.Hardy
