import HardyGM.Hub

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

inductive Tag (src : Hub H T τ x) (time : I → ℕ) : β → (Stamped Ω ⊕ Sigma ι) → Prop
  | keep (e : β) (h : e ∈ (rootedLocationCore (outer H T τ x).G (loc T τ x)).edgeSet) :
    Tag src time e (.inl (time x.1,(H x.1).φ e))
  | next (z : ι x.1) (h : z ∈ (T x.1).children x.2) :
    Tag src time (src.fresh (GM04.cross (τ x.1) ((T x.1).subtreeAt z) z)) (.inr ⟨x.1,z⟩)

omit [Preorder Ω] in
theorem labelled (src : Hub H T τ x) (time : I → ℕ) (e : src.core.G.edgeSet) :
    ∃ u, Tag src time e.val u := by
  rcases e with ⟨e,h⟩
  rw [src.heart.edgeSet_eq] at h
  rcases h with h|⟨_,⟨z,m,rfl⟩,rfl⟩
  · exact ⟨_,.keep e h⟩
  exact ⟨_,.next z m⟩

def label (src : Hub H T τ x) (time : I → ℕ) (e : src.core.G.edgeSet) :=
  (src.labelled time e).choose

omit [Preorder Ω] in
theorem tag (src : Hub H T τ x) (time : I → ℕ) (e : src.core.G.edgeSet) :
    Tag src time e.val (src.label time e) :=
  (src.labelled time e).choose_spec

abbrev Matching (H : I → Patchwork Ω α β) (T : ∀ i, RootedTree (ι i))
    (τ : ∀ i, ι i → RootedHypergraph α β) (time : I → ℕ) :=
  either (Stamped.rel (A := Ω) (· ≤ ·)) (earlier time H T τ)

def Link (src : Hub H T τ x) (dst : Hub H T τ y) (e f : β) :=
  src.core.φ e ≤ dst.core.φ f ∧
    (∀ B ∈ loc T τ y, f = dst.fresh B → ∃ A ∈ loc T τ x, e = src.fresh A) ∧
    (∀ A ∈ loc T τ x, e = src.fresh A → ∃ B ∈ loc T τ y, f = dst.fresh B ∧
      Simulated ((outer H T τ x).restrict A) ((outer H T τ y).restrict B))

include tree in
theorem sliced (src : Hub H T τ x) {z : ι x.1} (h : z ∈ (T x.1).children x.2) :
    PatchworkEquiv ((outer H T τ x).restrict (GM04.cross (τ x.1) ((T x.1).subtreeAt z) z))
      (outer H T τ ⟨x.1,z⟩) :=
  GM18.Patchwork.restrict_restrict_equiv (P := toPartialPatchwork (H x.1)) (src.sub tree)
    (src.heart.isRootedLocation.isComplemented ⟨z,h,rfl⟩).le

end Hub
end TreesOf

#print axioms TreesOf.Hub.sliced
end
end SCG.Hardy
