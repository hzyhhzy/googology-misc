import HardyGM.CoreCase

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


variable {G : ℕ → Fare} {θ' : ℕ → ℕ}

def relative (F : Fare) : Amplifier where
  val := factor F
  mono _ _ l := Nat.mul_le_mul_right _ (F.gain.mono (Nat.add_le_add_left
    (Nat.mul_le_mul_right 3 (Nat.succ_le_succ l)) _))
  pos _ := Nat.mul_pos (F.gain.pos _) (by decide)
  tame := (F.gain.tame.comp ((Tame.const (F.initial (top F))).add
    ((Tame.var.add (Tame.const 1)).mul (Tame.const 3)))).mul (Tame.const 9)

theorem relative_uniform (h : Costs.Uniform G) :
    TameOn (fun p => relative (G p)) := by
  have t := (Tame.const 3).add h.margin
  have v := h.used t
  obtain ⟨f,u,r⟩ := h.gain
  have a := Tame.var.max (v.upper.tame.add ((Tame.var.add (Tame.const 1)).mul (Tame.const 3)))
  refine ⟨_,(u.comp a).mul (Tame.const 9),?_⟩
  intro p x n m l
  apply Nat.mul_le_mul_right
  refine r _ _ _ (m.trans (le_max_left ..)) (le_trans ?_ (le_max_right ..))
  exact Nat.add_le_add ((v.dominated p).trans (v.upper.mono m))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ l))

theorem start_uniform (h : Costs.Uniform G) : Tame (fun p => start (G p)) := by
  have t := (Tame.const 3).add h.margin
  have v := h.used t
  have a := (t.add (Tame.const 3)).max v
  exact (((a.add t).add (Tame.const 32)).add ((Tame.const 2).add h.steps)).pow (Tame.const 2)

theorem peaking (h : Costs.Uniform G) (r : ∀ p, 5 ≤ p → rated p (G p))
    {N : ℕ → ℕ} (b : ∀ p, 5 ≤ p → tier (G p) ≤ N p) : PeakCores N := by
  refine ⟨_,_,start_uniform h,relative_uniform h,?_⟩
  intro p m j l P Y M L a
  exact Tiered.mono (r p m l Y M L a) (b p m) le_rfl
    (fun x => Nat.mul_le_mul_right _
      ((relative (G p)).mono (Nat.le_add_left (peak x) p)))

theorem tier_margin (F : Fare) (θ : ℕ) :
    tier (tangleFee F θ) = 3*θ+12+max F.margin (3*θ+6) := by
  rw [tier,top,tangle_margin]
  omega

theorem reduction (h : Costs.Uniform G) (k : Tame θ')
    (u : ∀ p, 5 ≤ p → 1 ≤ θ' p ∧ available p (θ' p) (G p)) :
    PeakCores (fun p => tier (tangleFee (G p) (θ' p))) :=
  peaking (h.tangles k) (fun p t => rate (u p t).1 (u p t).2) (fun _ _ => le_rfl)

theorem scale (h : Costs.Uniform G) (k : Tame θ')
    (u : ∀ p, 5 ≤ p → 1 ≤ θ' p ∧ available p (θ' p) (G p)) :
    scgOrdinal = bmsOrdinal ∧ ScaleEq lengthSCG hardy ∧ ScaleEq lengthSSCG hardy :=
  (reduction h k u).actual_scale (((Tame.const 3).add (h.tangles k).margin).add (Tame.const 4))

theorem polynomial (h : Costs.Uniform G) (k : Tame θ')
    (u : ∀ p, 5 ≤ p → 1 ≤ θ' p ∧ available p (θ' p) (G p))
    {B : ℕ → ℕ} (bp : Poly B)
    (z : ∀ p, 5 ≤ p → θ' p ≤ B p ∧ (G p).margin ≤ B p) :
    scgOrdinal = bmsOrdinal ∧ PolyEq lengthSCG hardy ∧ PolyEq lengthSSCG hardy := by
  have c : PeakCores (fun p => 6*B p+18) := by
    refine peaking (h.tangles k) (fun p t => rate (u p t).1 (u p t).2) ?_
    intro p t
    obtain ⟨a,b⟩ := z p t
    rw [tier_margin]
    omega
  exact c.actual (((Poly.const 6).mul bp).add (Poly.const 18))

end Core
#print axioms Core.scale
#print axioms Core.polynomial
end
end SCG.Hardy
