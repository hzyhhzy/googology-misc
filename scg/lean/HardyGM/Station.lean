import HardyGM.Swivel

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
open TreesOf
namespace Rotated
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable {rot : Motion Ω}

open Costs
variable {F : Fare} {cond : Prop} {C : Roster P (PartialPatchwork Ω α β)}
  {Y : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {z : I → ℕ}


structure Station (H : I → Patchwork Ω α β)
    (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) where
  key : Sigma ι
  base : PartialPatchwork Ω α β
  loc : Set (RootedHypergraph α β)
  fresh : RootedHypergraph α β → β
  heart : IsPlaceHeart (outer H T τ key) loc fresh base
  children : ∀ A ∈ loc, ∃ y, Grove.Child T key y ∧
    PatchworkEquiv ((outer H T τ key).restrict A) (outer H T τ y)

namespace Station
variable (X X' : Station H T τ)

def expanded : Expanded ((OrderIso.refl Ω).toOrderEmbedding) α β :=
  ⟨Grove.piece H T τ X.key,outer H T τ X.key,X.base,X.loc,X.fresh,
    identity_completion _,X.heart⟩

def target (A : X.loc) := (X.children A.val A.property).choose

omit [Preorder Ω] in
theorem child (A : X.loc) : Grove.Child T X.key (X.target A) :=
  (X.children A.val A.property).choose_spec.1

omit [Preorder Ω] in
theorem same (A : X.loc) :
    PatchworkEquiv ((outer H T τ X.key).restrict A.val) (outer H T τ (X.target A)) :=
  (X.children A.val A.property).choose_spec.2

theorem comp (A : X.loc) :
    IsCompletion (OrderIso.refl Ω).toOrderEmbedding (outer H T τ (X.target A))
      ((Grove.piece H T τ X.key).restrict A.val) :=
  (identity_completion ((Grove.piece H T τ X.key).restrict A.val)).congr_left (X.same A)

theorem forward (A : X.loc) (B : X'.loc)
    (e : Grove.sim (Grove.piece H T τ) (X.target A) (X'.target B)) :
    Simulated ((Grove.piece H T τ X.key).restrict A.val)
      ((Grove.piece H T τ X'.key).restrict B.val) :=
  GMT.transfer (X.comp A) (X'.comp B) e

theorem spun (A : X.loc) (B : X'.loc)
    (e : rot.sim (Grove.piece H T τ) (X.target A) (X'.target B)) :
    rot.flex ((Grove.piece H T τ X.key).restrict A.val)
      ((Grove.piece H T τ X'.key).restrict B.val) := by
  obtain ⟨t,u⟩ := e
  exact ⟨t,GMT.transfer (Motion.complete_roll (Motion.Extends.id rot) (X.comp A)) (X'.comp B) u⟩

def active (W : Family P (Sigma ι)) (C : Roster P (PartialPatchwork Ω α β))
    (time z L : Sigma ι → ℕ) :
    Family P (Station H T τ) where
  on s X := W.on s X.key ∧ (C.part (time X.key) (z X.key) (L X.key)).on s X.base
  grow e d := ⟨W.grow e d.1,(C.part _ _ _).grow e d.2⟩

def Has (C : Family P (PartialPatchwork Ω α β)) (s : P.Pt)
    (H : I → Patchwork Ω α β) (T : ∀ i, RootedTree (ι i))
    (τ : ∀ i, ι i → RootedHypergraph α β) (x : Sigma ι) :=
  ∃ X : Station H T τ, X.key = x ∧ C.on s X.base

end Station
end Rotated
#print axioms Rotated.Station.spun
end
end SCG.Hardy
