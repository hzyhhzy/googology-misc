import HardyGM.Attach

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
namespace TreesOf
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


namespace Hub
variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
  {src : Hub H T τ x} {dst : Hub H T τ y} {e f : β}

include tree in
theorem matched {u v : Stamped Ω ⊕ Sigma ι}
    (h : time x.1 < time y.1) (a : src.Tag time e u) (b : dst.Tag time f v)
    (p : Matching H T τ time u v) : Link src dst e f := by
  cases p with
  | left r =>
    cases a with
    | keep e a =>
      cases b with
      | keep f b =>
        refine ⟨?_,?_,?_⟩
        · rw [src.heart.φ_core a,dst.heart.φ_core b]
          exact WithBot.coe_le_coe.mpr (Stamped.value r h)
        · rintro B m rfl
          exact (dst.heart.newEdge_notMem_core m b).elim
        rintro A m rfl
        exact (src.heart.newEdge_notMem_core m a).elim
  | right r =>
    cases a with
    | next z a =>
      cases b with
      | next t b =>
        let A := GM04.cross (τ x.1) ((T x.1).subtreeAt z) z
        let B := GM04.cross (τ y.1) ((T y.1).subtreeAt t) t
        have la : A ∈ loc T τ x := ⟨z,a,rfl⟩
        have lb : B ∈ loc T τ y := ⟨t,b,rfl⟩
        refine ⟨?_,fun _ _ _ => ⟨A,la,rfl⟩,?_⟩
        · rw [src.heart.φ_newEdge la,dst.heart.φ_newEdge lb]
        intro A' la' e
        have k : A = A' := src.heart.injOn_newEdge la la' e
        rw [← k]
        have sim : Simulated (outer H T τ ⟨x.1,z⟩) (outer H T τ ⟨y.1,t⟩) :=
          simulated_toPartialPatchwork_iff.mpr (r.resolve_right (Nat.not_le_of_lt h))
        obtain ⟨u,v,g⟩ := sim
        exact ⟨B,lb,rfl,u,v,PatchworkEquiv.isRealizableExpansion_congr
          (src.sliced tree a).symm (dst.sliced tree b).symm g⟩

include tree in
theorem links (h : time x.1 < time y.1) (e : src.core.G.edgeSet) (f : dst.core.G.edgeSet)
    (p : Matching H T τ time (src.label time e) (dst.label time f)) :
    Link src dst e.val f.val :=
  matched tree h (src.tag time e) (dst.tag time f) p

include tree in
theorem glue {u : α → Set α} {v : β → β}
    (h : time x.1 < time y.1) (r : IsRealizableExpansion src.core dst.core u v)
    (p : ∀ e, ∃ f, v e.val = f.val ∧ Matching H T τ time (src.label time e) (dst.label time f)) :
    Grove.sim (Grove.piece H T τ) x y := by
  have l : ∀ e ∈ src.core.G.edgeSet, Link src dst e (v e) := by
    intro e m
    obtain ⟨f,k,z⟩ := p ⟨e,m⟩
    rw [show v e = _ from k]
    exact links tree h _ _ z
  apply simulated_toPartialPatchwork_iff.mp
  refine theorem_5_7_proof src.heart dst.heart r ?_ ?_
  · exact fun _ _ m n e => (l _ m).2.1 _ n e
  intro A a
  have m : src.fresh A ∈ src.core.G.edgeSet := by
    rw [src.heart.edgeSet_eq]
    exact .inr ⟨A,a,rfl⟩
  exact (l _ m).2.2 A a rfl

end Hub
end TreesOf

#print axioms TreesOf.Hub.glue
end
end SCG.Hardy
