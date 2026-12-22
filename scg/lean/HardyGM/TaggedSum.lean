import HardyGM.Compliance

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Family P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


def pairOf (x : Stamped (DisjointUnionQuasiOrder Ω Φ)) : Stamped Ω ⊕ Φ :=
  Sum.map (Prod.mk x.1) id x.2

def sumOf (Z : Family P (Stamped Ω)) (W : Family P Φ) (t : Φ → ℕ) :
    Family P (Stamped (DisjointUnionQuasiOrder Ω Φ)) where
  on s x := (Z.sum W).on s (pairOf x) ∧ ∀ y : Φ, x.2 = Sum.inr y → x.1 = t y
  grow e a := ⟨(Z.sum W).grow e a.1,a.2⟩

def sumCost (f : Stamped Ω → ℕ) (g : Φ → ℕ) (x : Stamped (DisjointUnionQuasiOrder Ω Φ)) :=
  sumPrice f g (pairOf x)

variable {t : Φ → ℕ} {W : Family P Φ}

omit [Preorder Ω] [Preorder Φ] in
theorem sum_left {x : Stamped Ω} (h : Z.on s x) (W : Family P Φ) (t : Φ → ℕ) :
    (sumOf Z W t).on s (x.1,Sum.inl x.2) :=
  ⟨h,fun _ e => by cases e⟩

omit [Preorder Ω] [Preorder Φ] in
theorem sum_right {y : Φ} (h : W.on s y) (Z : Family P (Stamped Ω)) (t : Φ → ℕ) :
    (sumOf Z W t).on s (t y,Sum.inr y) :=
  ⟨h,fun _ e => congrArg t (Sum.inr.inj e)⟩

theorem sum_post {g : Φ → ℕ} (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : Posted w c Z (Stamped.rel (· ≤ ·)) M i cost)
    (r : Posted w c W (Records (· ≤ ·) t) M i g) :
    Posted w c (sumOf Z W t) (Stamped.rel (· ≤ ·)) M (i+1) (sumCost cost g) := by
  refine (Posted.sum v l p r).rename pairOf (fun _ _ h => h.1)
    (fun _ _ _ => le_rfl) ?_
  rintro s ⟨x,(_|a)⟩ ⟨y,(_|b)⟩ u v e
  · cases e with
    | left h =>
      exact Or.imp (fun g => DisjointUnionLE.inl g) id h
  · cases e
  · cases e
  cases e with
  | right h =>
    rcases h with h|h
    · exact .inl (.inr h)
    exact .inr ((v.2 b rfl).le.trans (h.trans (u.2 a rfl).ge))

end Costs
#print axioms Costs.sum_post
end
end SCG.Hardy
