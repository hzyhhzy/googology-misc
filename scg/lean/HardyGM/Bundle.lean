import HardyGM.Quote
import HardyGM.Conjunction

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

open Costs
namespace Costs
variable {u₀ : Credit} {I J : Type} {D : Family P I} {time z L : I → ℕ}
  {C C' : Roster P A} {V : Roster P B} {F G : Fare}
  {w : Lane} {X : I → A} {Y : J → B}


def groupFee (F : Fare) (cards copies : ℕ) : Fare where
  margin := F.margin
  steps := F.steps+1+copies
  initial := (PaintCost.joinFee F cards).initial
  gain := ⟨⟨fun n => F.gain n + (4 + 8*copies),
    fun _ _ h => Nat.add_le_add_right (F.gain.mono h) _,fun _ => by omega⟩,
    F.gain.tame.add (Tame.const _)⟩

theorem Uniform.group {F : ℕ → Fare} {m n : ℕ → ℕ}
    (h : Uniform F) (u : Tame m) (v : Tame n) :
    Uniform (fun p => groupFee (F p) (m p) (n p)) := by
  refine ⟨h.margin,(h.steps.add (Tame.const 1)).add v,(PaintCost.join_uniform h u).initial,?_⟩
  obtain ⟨f,a,b⟩ := h.gain
  exact ⟨_,a.add ((Tame.const 4).add ((Tame.const 8).mul v.upper.tame)),fun _ _ _ i j =>
    Nat.add_le_add (b _ _ _ i j) (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((v.dominated _).trans (v.upper.mono i))) _)⟩

theorem Check.group [Finite B] [Finite J] (box : A → B)
    (p : Nat.card B ≤ d) (q : Nat.card J ≤ n) (T : J → A → A → Prop)
    (a : ∀ j, Check C (T j) M u₀ F)
    (r : ∀ x y, box x = box y → (∀ j, T j x y) → R x y) :
    Check C R M u₀ (groupFee F d n) := by
  intro k Q f I X D N w c i time L z b u m e
  have v : k ≤ w.top := (Nat.le_add_right ..).trans b.room
  have q₀ : F.initial w.top+d ≤ c := b.seed
  have h : Ready F Q N w c := ⟨b.seen,b.room,b.start,by omega⟩
  let _ := Fintype.ofFinite B
  have g := Posted.finite (i := i+F.steps) b.seen v
    (show Fintype.card B ≤ c from by rw [← Nat.card_eq_fintype_card];omega)
    (allOf Q B) Eq (fun _ => rfl)
  let rate := fun x => F.gain (z x)*L x+4
  have h₀ : Posted w c D (fun x y => box (X x) = box (X y)) N (i+F.steps+1) rate :=
    g.rename (box ∘ X) (fun _ _ _ => trivial) (fun _ _ _ => Nat.le_add_left ..)
      (fun _ _ _ _ _ a => a)
  have h₁ : ∀ j, Posted w c D (Records (fun x y => T j (X x) (X y)) time)
      N (i+F.steps+1) rate := by
    intro j
    have g := a j f X D h u m ⟨e.on,e.pos,fun _ _ l => (Nat.le_add_right _ d).trans
      (e.size _ _ l),e.clock⟩
    exact Posted.grow g (Nat.le_succ _) (fun _ => Nat.le_add_right ..)
  rw [show i+(groupFee F d n).steps = i+F.steps+1+n by
    change i+(F.steps+1+n) = _;omega]
  have v' := Posted.meet_all (T := fun j x y => T j (X x) (X y))
    (R := fun x y => R (X x) (X y)) b.seen v h₀ h₁ q (fun _ _ => r _ _)
  refine Posted.grow v' le_rfl ?_
  intro x
  change F.gain (z x)*L x+4+8*n ≤ (F.gain (z x)+(4+8*n))*L x
  rw [Nat.add_assoc,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (e.pos _)) _

end Costs
#print axioms Costs.Check.group
#print axioms Costs.Uniform.group
end
end SCG.Hardy
