import HardyGM.Buds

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


variable {F G : Fare}
  {ι : Ω ↪o Φ} {W : Family P (Stamped Φ)} {rate : Stamped Φ → ℕ}
  {E : I → Expanded ι α β}

def priceBy (G : Fare) (z L : I → ℕ) (x : I) := G.gain (z x)*L x

def nextCost (G : Fare) (z L : I → ℕ) (x : I) := (G.gain (z x)+5)*L x

theorem nextCost_left (lp : ∀ x, 0 < L x) (G : Fare) (z : I → ℕ) (x : I) :
    L x + 5 ≤ nextCost G z L x := by
  have u := Nat.le_mul_of_pos_left (L x) (G.gain.pos (z x))
  have v := lp x
  rw [nextCost,Nat.add_mul]
  omega

theorem nextCost_right (lp : ∀ x, 0 < L x) (G : Fare) (z : I → ℕ) (x : I) :
    priceBy G z L x + 5 ≤ nextCost G z L x := by
  unfold priceBy nextCost
  rw [Nat.add_mul]
  have v := lp x
  omega

abbrev main (E : I → Expanded ι α β) (x : I) :=
  Mask.marked (E x) (fun A => (⟨x,A⟩ : Tip E))

theorem heart_budget [Preorder (Tip E)] (h : Ready (joined F G) P M w c)
    (a : Budgeted w c (fun i => (E i).whole) D M i W rate
      ((joined F G).initial w.top) time L z)
    (p : Posted w c (buds D E) (Records (· ≤ ·) (inherited E time))
      M (i+G.steps) (inherited E (priceBy G z L))) :
    Budgeted w c (main E) D M (i+G.steps+1) (sumOf W (buds D E) (inherited E time))
      (sumCost rate (inherited E (priceBy G z L))) (F.initial w.top)
      time (nextCost G z L) (fun x => stretch (z x)) := by
  refine ⟨sum_post h.seen ((Nat.le_add_right ..).trans h.room)
    (Posted.up a.paid (Nat.le_add_right i G.steps)) p,?_,?_,?_⟩
  · intro s x d e m
    change e ∈ (E x).base.G.edgeSet at m
    rw [(E x).heart.edgeSet_eq] at m
    unfold main
    rcases m with m|⟨A,l,rfl⟩
    · rw [Mask.oldLabel _ _ m]
      obtain ⟨b,t⟩ := a.used s x d e (Mask.partEdge _ m)
      exact ⟨sum_left b _ _,(Nat.add_le_add_right t _).trans (nextCost_left a.pos _ _ _)⟩
    rw [Mask.newLabel _ _ l]
    let y : Tip E := ⟨x,A,l⟩
    have b : (buds D E).on s y := d
    exact ⟨sum_right b _ _,nextCost_right a.pos _ _ _⟩
  · intro x
    exact (a.pos x).trans_le ((Nat.le_add_right ..).trans (nextCost_left a.pos _ _ _))
  intro s x d
  obtain ⟨b,t,u⟩ := a.size s x d
  obtain ⟨p,q⟩ := Mask.main_size (E x) t u
  have l : z x ≤ stretch (z x) := (Nat.le_add_right ..).trans (stretch_le _)
  exact ⟨((le_max_left ..).trans b).trans l,p.trans l,q.trans (stretch_le _)⟩

end Costs
#print axioms Costs.heart_budget
end
end SCG.Hardy
