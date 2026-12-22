import HardyGM.FlexBudgetTag
import GM.NarrowSharp

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

variable {X₀ : GradedSurface} {S : Type} [TopologicalSpace S]
  {C : CuffParam X₀.S} {R : Patchwork Ω α β} {B : Side X₀ C R}
  {Γ : I → GM20.Painting S} {φ : I → Set S → Ω}
  {g : ℕ → ℕ} {N : ℕ}

def units (n : ℕ) := List.replicate n ()

theorem unit_units (n : ℕ) :
    wordPrice (fun _ : Unit => 4) (units n) ≤ 3^n*(3*n+22) := by
  induction n with
  | zero => simp [units,wordPrice]
  | succ n ih =>
    rw [units,List.replicate_succ,wordPrice,List.length_replicate,Nat.pow_succ,Nat.mul_assoc]
    unfold units at ih
    have z : 3*n+25 ≤ 3^n*(3*n+25) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have a : 3^n*(3*n+25) = 3^n*(3*n+22)+3^n*3 := by rw [← Nat.mul_add]
    have p : 0 < 3^n := Nat.pow_pos (by decide)
    rw [show 3*(n+1)+22 = 3*n+25 by omega,Nat.mul_left_comm]
    omega

theorem seq_le {I : Type} {R : I → I → Prop} {l t : List I} (a : Subword R l t) :
    l.length ≤ t.length := by
  induction a with
  | nil _ => exact Nat.zero_le _
  | skip _ ih => exact ih.trans (Nat.le_succ _)
  | cons _ _ ih => exact Nat.succ_le_succ ih

theorem vacant [Nonempty S] [T2Space S]
    (v : Shown P M w.start c) (l : j+1 ≤ w.top) (t : 1 ≤ c)
    (size : ∀ s x, D.on s x → (Γ x).N.ncard ≤ z x)
    (nil : ∀ s x, D.on s x → ¬(Γ x).C.Nonempty) :
    Posted w c D (Records (Halls.loose A Γ φ) time) M (i+4)
      (fun x => 3^(z x)*(3*z x+22)) := by
  have a := Posted.finite (i := i) v ((Nat.le_succ _).trans l)
    (show Fintype.card Unit ≤ c by simpa) (allOf P Unit) Eq (fun _ => rfl)
  refine (Posted.words v l t a).rename (fun x => units (Γ x).N.ncard)
    (fun _ _ _ _ _ => trivial) ?_ ?_
  · intro s x e
    exact (unit_units _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (size s x e)) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size s x e)) _))
  intro s x y d e b
  have o := seq_le b
  simp only [units,List.length_replicate] at o
  have m := Set.not_nonempty_iff_eq_empty.mp (nil _ _ d)
  obtain ⟨v,r⟩ := isLinearInflation_of_empty m
    (Set.not_nonempty_iff_eq_empty.mp (nil _ _ e)) o
  exact Or.inl ⟨fun _ => 1,v,id,by rw [tilt_one]; exact r,
    fun _ h => False.elim (m ▸ h : _ ∈ (∅ : Set (Set S)))⟩

#print axioms vacant

end Flex
end
end SCG.Hardy
