import HardyGM.PostWords
import HardyGM.Tags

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

variable {I : Type} {C : I → Type} {U : ∀ i, Family P (C i)}
  {T : ∀ i, C i → C i → Prop} {F : ∀ i, C i → ℕ} {w : Lane}

theorem Posted.indexed [Fintype I] (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : Fintype.card I ≤ c) (a : ∀ m, Posted w c (U m) (T m) M i (F m)) :
    Posted w c (union U) (samePart T) M (i+1) (fun x => F x.1 x.2+5) := by
  have h := Priced.indexed (w.largeAt i) (w.shown v i) a
  refine (Billing.next h l).enlarge le_rfl ?_
  unfold Lane.setup
  let n := c+w.top+32+i
  change n^2 + _ + _ + _ + _ ≤ (n+1)^2
  rw [Nat.pow_two,Nat.pow_two,Nat.add_mul n 1 (n+1),Nat.mul_add n n 1,Nat.one_mul,Nat.mul_one]
  unfold n
  omega

theorem Posted.cover [Finite I] (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : Nat.card I ≤ c) {G : I → Family P A}
    (a : ∀ m, Posted w c (G m) R M i f) (e : ∀ s x, D.on s x → ∃ m, (G m).on s x) :
    Posted w c D R M (i+1) (fun x => f x+5) := by
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at p
  have h := Posted.indexed (C := fun _ : I => A) (U := G) (T := fun _ => R) (F := fun _ => f)
    v l p a
  refine h.represent (fun x y => y.2 = x) ?_ ?_
  · intro s x d
    obtain ⟨m,r⟩ := e s x d
    exact ⟨⟨m,x⟩,r,rfl,le_rfl⟩
  rintro _ _ _ _ rfl rfl m
  cases m
  assumption

#print axioms Posted.cover
end
end SCG.Hardy
