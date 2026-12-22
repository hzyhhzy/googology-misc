import HardyConnected
import SCGRelative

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

/-- One stage can pay for a binary split, a product or a minimal step.
The parameter u controls finite tags and the largest frame dimension. -/
structure Allowance where
  limit : ℕ
  tags : ℕ
  layer : ℕ → ℕ
  setup : ℕ → ℕ
  next : ∀ i, layer i + limit + 6 ≤ layer (i+1)
  pay : ∀ i, setup i + layer i + limit + tags + 16 ≤ setup (i+1)

namespace Allowance

variable (b : Allowance) {i m : ℕ}

theorem layer_mono : Monotone b.layer :=
  monotone_nat_of_le_succ fun i => (Nat.le_add_right (b.layer i) b.limit).trans
    ((Nat.le_add_right ..).trans (b.next i))

theorem setup_mono : Monotone b.setup := by
  apply monotone_nat_of_le_succ
  intro i
  have a := b.pay i
  omega

def cap (u v n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => cap u v n i + u + 6

def initial (u v n c : ℕ) : ℕ → ℕ
  | 0 => c
  | i+1 => initial u v n c i + cap u v n i + u + v + 16

def start (u v n c : ℕ) : Allowance where
  limit := u
  tags := v
  layer := cap u v n
  setup := initial u v n c
  next _ := le_rfl
  pay _ := le_rfl

theorem poly {F : ℕ → ℕ} (u v i : ℕ) (h : Poly F) :
    Poly (fun p => cap u v (F p) i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact (ih.add (Poly.const u)).add (Poly.const 6)

theorem elem {F G : ℕ → ℕ} (u v i : ℕ) (h : Poly F) (g : Elementary G) :
    Elementary (fun p => initial u v (F p) (G p) i) := by
  induction i with
  | zero => exact g
  | succ i ih =>
    exact (((ih.add (poly u v i h).elem).add (Elementary.const u)).add
      (Elementary.const v)).add (Elementary.const 16)

end Allowance

abbrev AtStage (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ)
    (b : Allowance) (i : ℕ) (f : A → ℕ) :=
  Tiered D R M (b.layer i) (b.setup i) f

namespace AtStage
variable {b : Allowance} {i w : ℕ}

theorem later (h : AtStage D R M b i f) (l : i ≤ w) : AtStage D R M b w f :=
  Tiered.join h (b.layer_mono l) (b.setup_mono l)

theorem split {U V : Family P A} {p q : A → ℕ}
    (dim : j ≤ b.limit) (h : AtStage U R M b i p) (k : AtStage V R M b i q)
    (a : A → Prop) (l : ∀ s x, D.on s x → a x → U.on s x ∧ p x+5 ≤ f x)
    (r : ∀ s x, D.on s x → ¬a x → V.on s x ∧ q x+5 ≤ f x) :
    AtStage D R M b (i+1) f := by
  have o := b.next i
  have t := b.pay i
  exact Tiered.join (Tiered.split h k a l r) (by omega) (by omega)

theorem merge {U V : Family P A} {p q : A → ℕ}
    (dim : j ≤ b.limit) (h : AtStage U R M b i p) (k : AtStage V R M b i q)
    (a : A → Prop) (l : ∀ x, p x+5 ≤ f x) (r : ∀ x, q x+5 ≤ f x) :
    AtStage (Family.merge a U V) R M b (i+1) f :=
  split dim h k a (fun _ x h e => ⟨h.1 e,l x⟩) (fun _ x h e => ⟨h.2 e,r x⟩)

theorem finite [Fintype A] (dim : j ≤ b.limit) (size : Fintype.card A ≤ b.tags)
    (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ) (h : ∀ x, R x x) :
    AtStage D R M b (i+1) (fun _ => 4) := by
  have o := b.next i
  have t := b.pay i
  exact Tiered.join (Tiered.finite D R M h) (by omega) (by omega)

theorem product (dim : j ≤ b.limit) (h : AtStage D R M b i f)
    (k : AtStage E S M b i g) :
    AtStage (D.pair E) (both R S) M b (i+1) (prodPrice f g) := by
  have o := b.next i
  have t := b.pay i
  exact Tiered.join (Tiered.product h k) (by omega) (by omega)

end AtStage

#print axioms Allowance.elem
#print axioms AtStage.merge

end
end SCG.Hardy
