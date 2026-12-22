import HardyWords
import SCGBag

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

variable {I : Type} [Fintype I] {u : I → A}

theorem bag_weight (v : Fintype.card I ≤ n) (b : ∀ i, f (u i) ≤ d) :
    wordPrice f (Upper.pack u) ≤ 3^n*(d+3*n+21) := by
  have l : (Upper.pack u).length ≤ n := by simpa [Upper.pack] using v
  refine (word_weight (f := f) l (d := d) ?_).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))
  intro x h
  obtain ⟨i,rfl⟩ := pack_mem h
  exact b i

theorem Tiered.bag (k : Tiered E S M n c g) (I : A → Type) [∀ x, Fintype (I x)]
    (label : ∀ x, I x → B)
    (on : ∀ s x, D.on s x → ∀ i, E.on s (label x i))
    (price : ∀ s x, D.on s x → wordPrice g (Upper.pack (label x)) ≤ f x)
    (refl : ∀ s x y, D.on s x → D.on s y → ∀ f : I x → I y, Function.Injective f →
      (∀ i, S (label x i) (label y (f i))) → R x y) :
    Tiered D R M (n+3*j+14) (c+3*n+6*j+55) f := by
  refine (Tiered.words k).rename (fun x => Upper.pack (label x)) ?_ price ?_
  · intro s x h y m
    obtain ⟨i,rfl⟩ := pack_mem m
    exact on _ _ h i
  intro s x y a b h
  obtain ⟨f,u,p⟩ := pack_match h
  exact refl _ _ _ a b f u p

#print axioms Tiered.bag

end
end SCG.Hardy
