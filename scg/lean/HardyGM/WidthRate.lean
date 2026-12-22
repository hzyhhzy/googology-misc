import HardyGM.Small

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT SCG.GMT.SmallBag
namespace WidthCost
variable {α β Ω I : Type} [Preorder Ω] {w : Lane} {m : ℕ}

variable {H : A → Patchwork Ω α β} {time : A → ℕ}
namespace Code
variable (C : Code H time R S)

theorem at_most (v : Shown P M w.start c) (l : j+1 ≤ w.top)
    (a : Posted w c E S M i g) (p : C.Good D E g h)
    (n : ℕ) (sz : extra n ≤ c) (card : ∀ s x, D.on s x → (H x).G.vertexSet.ncard ≤ n) :
    Posted w c D (Records R time) M (i+6+n) (fun x => weight H h x + 5*n) := by
  induction n generalizing D with
  | zero =>
    exact C.exact_n v l a p 0 sz (fun s x m => Nat.eq_zero_of_le_zero (card s x m))
  | succ n ih =>
    let small := fun x => (H x).G.vertexSet.ncard ≤ n
    let low := D.subset small
    let high := D.subset (fun x => ¬small x)
    have b := ih (D := low) (fun _ _ t => p _ _ t.1) ((extra_up (Nat.le_succ n)).trans sz)
      (fun _ _ t => t.2)
    have r := C.exact_n (D := high) v l a (fun _ _ t => p _ _ t.1) _ sz
      (fun s x t => Nat.le_antisymm (card s x t.1) (Nat.lt_of_not_ge t.2))
    refine Posted.split v (by omega) b (Posted.up r (Nat.le_add_right _ n)) small ?_ ?_
    · exact fun _ _ h s => ⟨⟨h,s⟩,by omega⟩
    exact fun _ _ h s => ⟨⟨h,s⟩,by omega⟩

def rate (n m : ℕ) := 3^m*(3*m+39)+12+5*n

omit [Preorder Ω] in
theorem rate_bound (x : A) {L : A → ℕ}
    (e : (H x).G.edgeSet.ncard ≤ m) (u : h x ≤ 6*L x) (p : 0 < L x) :
    weight H h x + 5*n ≤ rate n m*L x := by
  have r : h x + 3*(H x).G.edgeSet.ncard + 33 ≤ (3*m+39)*L x := by
    have z := Nat.le_mul_of_pos_right (3*m) p
    rw [Nat.add_mul]
    omega
  unfold weight amount rate
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) e) r)
    (Nat.le_mul_of_pos_right _ p)) (Nat.le_mul_of_pos_right _ p)

theorem final (v : Shown P M w.start c) (l : j+1 ≤ w.top)
    (a : Posted w c E S M i g) {L edges : A → ℕ}
    (p : C.Good D E g (fun x => 6*L x)) (positive : ∀ x, 0 < L x)
    (n : ℕ) (sz : extra n ≤ c) (card : ∀ s x, D.on s x → (H x).G.vertexSet.ncard ≤ n)
    (max_edges : ∀ s x, D.on s x → (H x).G.edgeSet.ncard ≤ edges x) :
    Posted w c D (Records R time) M (i+6+n) (fun x => rate n (edges x)*L x) :=
  (C.at_most v l a p n sz card).rename id (fun _ _ t => t)
    (fun s x h => rate_bound _ (max_edges s x h) le_rfl (positive x)) (fun _ _ _ _ _ t => t)

theorem tame {f g : ℕ → ℕ} (a : Tame f) (b : Tame g) :
    Tame (fun n => rate (f n) (g n)) :=
  ((((Tame.const 3).pow b).mul (((Tame.const 3).mul b).add (Tame.const 39))).add
    (Tame.const 12)).add ((Tame.const 5).mul a)

end Code
end WidthCost

#print axioms WidthCost.Code.final
#print axioms WidthCost.Code.tame

end
end SCG.Hardy
