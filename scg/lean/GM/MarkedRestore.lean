import GM.MarkedStar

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

omit [Preorder Ω] [Preorder Φ] in
theorem same_rem {X : Patchwork Φ α β} (b : SameBase X R) (h : X.IsRemovable) :
    R.IsRemovable := by
  intro e k
  have m : e ∈ X.G.edgeSet := b.edgeSet_eq ▸ k
  change emptySubgraph (R.G.ends e) ∈ R.Δ e
  rw [b.Δ_eq m,show R.G.ends e = X.G.ends e from by simp only [Hypergraph.ends,b.inc_eq]]
  exact h _ m

theorem park (d : Offer A Y U) (u : Valid A Y U s R J)
    (j : Fits (star 𝓕) N R J) (a : ∀ W ∈ 𝓕, IsActive W.base) :
    ∃ X L, Fits 𝓕 N X L ∧ Valid (above A) Y.bottom U.bottom s X L ∧ Park A R J X L := by
  obtain ⟨W,⟨B,h,g,k,r,v,y⟩,o,c⟩ := j
  have eq : W.marks = B.marks ∩ R.G.edgeSet := by rw [o.G_eq,v]
  rw [eq] at c
  let L := J ∪ (B.marks \ R.G.edgeSet)
  let X := B.base.relabel (pad R)
  refine ⟨X,L,⟨B,h,isCompletionOf_relabel _ _,?_,?_⟩,⟨?_,?_⟩,⟨?_,fun _ => rfl,?_,
    same_rem o.sameBase y⟩⟩
  · exact union_subset (c.sub.trans inter_subset_left) sdiff_subset
  · refine (ncard_le_ncard ?_ ((B.finite.inter_of_left _).sdiff)).trans c.few
    intro e n
    have m : e ∈ R.G.edgeSet := not_not.mp fun f => n.2 (Or.inr ⟨n.1,f⟩)
    exact ⟨⟨n.1,m⟩,fun t => n.2 (Or.inl t)⟩
  · intro e _ x z
    change (x : WithBot Ω) = pad R e at z
    unfold pad at z
    split at z
    · rename_i m
      exact (WithBot.coe_inj.mp z).symm ▸ u.1 _ m
    exact False.elim (WithBot.coe_ne_bot z)
  · rintro e (m|m)
    · obtain ⟨p,t⟩ := u.2 e m
      refine ⟨p,fun x z => ?_⟩
      change (x : WithBot Ω) = (above A).act p (pad R e) at z
      rw [pad,ite_eq_left (c.sub m).2] at z
      have i : x = A.act p (R.φ e) := WithBot.coe_inj.mp z
      exact i.symm ▸ t
    refine ⟨1,fun x z => ?_⟩
    rw [Motion.one] at z
    change (x : WithBot Ω) = pad R e at z
    rw [pad,ite_eq_right m.2] at z
    exact False.elim (WithBot.coe_ne_bot z)
  · have l : IsCompletionOf (B.base.restrict W.base.G) (X.restrict W.base.G) :=
      ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    refine ⟨?_,?_,?_,a _ h⟩
    · rw [o.G_eq]
      exact g
    · rw [o.G_eq]
      exact k
    rw [o.G_eq]
    exact l.symm.trans (r.trans o)
  intro e he m
  have i := m.resolve_right (fun g => g.2 he)
  exact ⟨i,u.live d i⟩

theorem Rated.star (h : Rated 𝓕) (a : ∀ W ∈ 𝓕, IsActive W.base) :
    Rated (Marked.star 𝓕) := by
  refine ⟨(theorem_4_11_proof h.static ?_).mono ?_,?_⟩
  · rintro _ ⟨W,m,rfl⟩
    exact a _ m
  · rintro _ ⟨W,⟨B,m,g,i,o,_⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ m,g,i,o⟩
  intro j P Ω I _ _ A Y U D N d G M u c
  have : WellQuasiOrderedLE (WithBot Ω) := bottom_wqo
  exact h.bridge N d.above (fun i => Park A (G i) (M i))
    (fun s i e => park d (u s i e) (c s i e) a) (fun _ _ _ _ _ _ b k => b.back k)

#print axioms Rated.star

end Marked

end Halls

end
end SCG.GMT
