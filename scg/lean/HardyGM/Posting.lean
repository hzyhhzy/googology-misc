import HardyGM.Lane
import HardyGM.Grid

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

variable {W : Lane} {g' : A → ℕ}

def Lane.setup (W : Lane) (c i : ℕ) := (c+W.top+32+i)^2

theorem Lane.setup_next (W : Lane) (c i : ℕ) (l : j ≤ W.top) :
    W.setup c i+(c+W.top+3+i)+j+24 ≤ W.setup c (i+1) := by
  unfold Lane.setup
  let n := c+W.top+32+i
  change n^2 + _ + _ + _ ≤ (n+1)^2
  rw [Nat.pow_two,Nat.pow_two,Nat.add_mul n 1 (n+1),Nat.mul_add n n 1,Nat.one_mul,Nat.mul_one]
  unfold n
  omega

abbrev Posted (W : Lane) (c : ℕ) (D : Family P A) (R : A → A → Prop)
    (M : P.Pt → ℕ) (i : ℕ) (f : A → ℕ) := Billing W D R M i (W.setup c i) f

theorem Posted.grow (p : Posted W c D R M i f) (v : i ≤ n) (u : ∀ x, f x ≤ g' x) :
    Posted W c D R M n g' :=
  Billing.more p v (Nat.pow_le_pow_left (Nat.add_le_add_left v _) _) u

theorem Posted.up (p : Posted W c D R M i f) (v : i ≤ n) :
    Posted W c D R M n f :=
  Posted.grow p v (fun _ => le_rfl)

theorem Rooted.posted (p : Rooted D R M f) (W : Lane) (c i : ℕ) :
    Posted W c D R M i f :=
  p.priced.enlarge (W.largeAt i) (Nat.zero_le _)

theorem Posted.empty (e : ∀ s x, ¬D.on s x) : Posted W c D R M i f := by
  intro s
  exact ⟨0,Ω_pos _,Sized.mk Hull.zero (Short.zero _)
    (fun _ d _ => (e _ _ d).elim)⟩

theorem Posted.split {U V : Family P A} {p q : A → ℕ}
    (v : Shown P M W.start c) (t : j ≤ W.top)
    (h : Posted W c U R M i p) (k : Posted W c V R M i q) (a : A → Prop)
    (l : ∀ s x, D.on s x → a x → U.on s x ∧ p x+5 ≤ f x)
    (r : ∀ s x, D.on s x → ¬a x → V.on s x ∧ q x+5 ≤ f x) :
    Posted W c D R M (i+1) f := by
  have z := Priced.split (W.largeAt i) (W.shown v i) h k a l r
  have b := W.setup_next c i t
  exact (Billing.next z t).enlarge le_rfl (by omega)

theorem Posted.merge {U V : Family P A} {p q : A → ℕ}
    (v : Shown P M W.start c) (t : j ≤ W.top)
    (h : Posted W c U R M i p) (k : Posted W c V R M i q) (a : A → Prop)
    (l : ∀ x, p x+5 ≤ f x) (r : ∀ x, q x+5 ≤ f x) :
    Posted W c (Family.merge a U V) R M (i+1) f :=
  Posted.split v t h k a (fun _ _ d m => ⟨d.1 m,l _⟩) (fun _ _ d m => ⟨d.2 m,r _⟩)

theorem Posted.product (v : Shown P M W.start c) (t : j ≤ W.top)
    (a : Posted W c D R M i f) (b : Posted W c E S M i g) :
    Posted W c (D.pair E) (both R S) M (i+1) (prodPrice f g) := by
  have z := Priced.grid (W.largeAt i) (W.shown v i) a b
  have p := W.setup_next c i t
  exact (Billing.next z t).enlarge le_rfl (by omega)

theorem Posted.minimal {U : Parts D R} (v : Shown P M W.start c) (t : j ≤ W.top)
    (rule : Freight U (W.step i) M (W.setup c i) f g') (z : Enough U f g') :
    Posted W c D R M (i+1) f := by
  have p := W.setup_next c i t
  exact (Billing.next (transport rule z (W.largeAt i) (W.shown v i)) t).enlarge le_rfl (by omega)

#print axioms Posted.merge
#print axioms Posted.minimal

end
end SCG.Hardy
