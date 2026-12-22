import HardyGM.CoreInput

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
namespace Core
variable {p : ℕ} {Y : Family P (CutNode p)} {L : Envelope}
  {w : Lane} {F : Costs.Fare} {x : LargeCore p}


open Costs LargeCore
variable {θ : ℕ} {U : Motion (Ink p)}


def sound (U : Motion (Ink p)) :=
  ∀ x y : LargeCore p, U.flex (patch x) (patch y) → relates x y

theorem stationary (p : ℕ) : sound (Motion.trivial (Ink p)) := by
  rintro x y ⟨t,e⟩
  have h : (Motion.trivial (Ink p)).roll t (patch x) = patch x := by
    simp [Motion.roll,Motion.trivial,Motion.word]
  rw [h] at e
  obtain ⟨φ,⟨a⟩,b⟩ := unpack e
  exact a.related b

def available (p θ : ℕ) (F : Fare) :=
  ∀ {j : ℕ}, j ≤ 3 → ∀ {P : Frame j} (Y : Family P (CutNode p))
    (M : P.Pt → ℕ) (L : Envelope),
    Rooted Y CutNode.rel M (chargeAt CutNode.size L) →
    ∃ (cond : Prop) (U : Motion (Ink p)) (C : Roster P (PartialPatchwork (Ink p) ℕ (Option ℕ))),
      U.Compatible (· ≤ ·) ∧ sound U ∧ (cond → WellQuasiOrderedLE (Ink p)) ∧
      (cond → WellBehaved (support C.all)) ∧ Price (origin Y M L) U C cond F ∧
      ∀ s x, (active Y).on s x → GMT.isolated
        (C.part (peak x) (size (tangleFee F θ) (peak x)) (9*L (peak x))) θ s (patch x)

def rated (p : ℕ) (F : Fare) :=
  ∀ {j : ℕ}, j ≤ 3 → ∀ {P : Frame j} (Y : Family P (CutNode p))
    (M : P.Pt → ℕ) (L : Envelope),
    Rooted Y CutNode.rel M (chargeAt CutNode.size L) →
    Tiered (active Y) (Records relates peak) M (tier F) (start F)
      (fun x => factor F (peak x) * L (peak x))

theorem rate (p₀ : 1 ≤ θ) (a : available p θ F) :
    rated p (tangleFee F θ) := by
  intro j l P Y M L u
  obtain ⟨cond,U,C,cr,sound,hz,wb,o,e⟩ := a l Y M L u
  let G := tangleFee F θ
  have v := Costs.tangles p₀ cr hz wb o (ready G l M)
    ⟨(lane G).largeAt _,Nat.zero_le _⟩ (input G l u) (carried Y M L G)
    (fun _ _ _ => by
      ext v
      change v ∈ ([] : List ℕ) ↔ v ∈ (∅ : Set ℕ)
      simp)
    (fun _ x _ => patch_robust x) e
  have w := (lane G).before (2+G.steps)
  refine (v.enlarge w.le le_rfl).rename id (fun _ _ d => d) ?_ ?_
  · intro s x _
    exact (Nat.mul_assoc (G.gain (size G (peak x))) 9 (L (peak x))).ge
  exact fun _ x y _ _ r => Or.imp (sound x y) id r

theorem flat {m : ℕ} (l : j ≤ 3) (a : Rooted Y CutNode.rel M (chargeAt CutNode.size L)) :
    let F := narrowFee m
    Tiered ((active Y).subset (fun x => TreeWidthLE (patch x).G m))
      (Records relates peak) M (tier F) (start F)
      (fun x => factor F (peak x) * L (peak x)) := by
  intro F
  have d := input F l a
  let D := (active Y).subset (fun x => TreeWidthLE (patch x).G m)
  have b : Budgeted (lane F) (seed F) patch D M 2 (labels Y) (price L)
      (F.initial (lane F).top) peak (fun x => 9*L (peak x)) (size F ∘ peak) :=
    ⟨d.paid,fun _ _ h => d.used _ _ h.1,d.pos,fun _ _ h => d.size _ _ h.1⟩
  have h := ready F l M
  have t : WidthCost.extra (m+1)+m+8 ≤ seed F := h.seed
  have g : m+8 ≤ F.initial (lane F).top := by
    change m+8 ≤ WidthCost.extra (m+1)+m+8
    omega
  have v := width_post h.seen (m := m) (by rw [Nat.add_assoc];exact h.room) h.start
    (shrink b g) (by omega) (fun _ x _ => patch_robust x) (fun _ _ r => r.2)
  refine (v.enlarge ((lane F).before (2+F.steps)).le le_rfl).rename id
    (fun _ _ d => d) ?_ ?_
  · intro s x _
    exact (Nat.mul_assoc (F.gain (size F (peak x))) 9 (L (peak x))).ge
  exact fun _ x y _ _ r => Or.imp (fun e => stationary p x y ((Motion.trivial _).of_sim e)) id r

end Core
#print axioms Core.rate
#print axioms Core.flat
end
end SCG.Hardy
