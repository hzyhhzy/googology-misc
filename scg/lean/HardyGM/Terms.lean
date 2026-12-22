import HardyGM.Zones
import HardyEnvelope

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

namespace Tame

def upper {f : ℕ → ℕ} (p : Tame f) : Amplifier :=
  ⟨⟨fun n => pulse p.choose (n+1),fun _ _ h => pulse.mono _ (Nat.succ_le_succ h),
    fun _ => (Nat.succ_pos _).trans (pulse.above ..)⟩,Tame.phase p.choose⟩

theorem dominated {f : ℕ → ℕ} (p : Tame f) (n : ℕ) : f n ≤ p.upper n :=
  p.choose_spec n

end Tame

def usedIndex (D : Family P A) (x : A) := ∃ s, D.on s x

theorem Priced.all_index (h : Priced (D.cut (usedIndex D)) (onCut R (usedIndex D))
    γ M c (fun x => f x.val)) : Priced D R γ M c f := by
  refine h.represent (fun x y => x = y.val) ?_ ?_
  · intro s x u
    exact ⟨⟨x,⟨s,u⟩⟩,u,rfl,le_rfl⟩
  exact fun _ _ _ _ h k r => h.symm ▸ k.symm ▸ r


open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
namespace TreesOf
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable [Infinite β]
  {Z : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {m : ℕ}

def Fits (H : I → Patchwork Ω α β) (m : ℕ) (z : I → ℕ) (x : I) :=
  m ≤ z x ∧ (H x).G.vertexSet.ncard ≤ z x ∧ (H x).G.edgeSet.ncard ≤ z x

structure Budgeted (w : Lane) (c : ℕ) (H : I → Patchwork Ω α β)
    (D : Family P I) (M : P.Pt → ℕ) (i : ℕ) (Z : Family P (Stamped Ω))
    (cost : Stamped Ω → ℕ) (m : ℕ) (time L z : I → ℕ) : Prop where
  paid : Posted w c Z (Stamped.rel (· ≤ ·)) M i cost
  used : Used D Z time L H cost
  pos : ∀ x, 0 < L x
  size : ∀ s x, D.on s x → Fits H m z x

def overheadAt (m : ℕ) := 2^(m+1+2)*(m+1+7+5)

theorem width_overhead : Tame overheadAt :=
  ((Tame.var.add (Tame.const 1)).add (Tame.const 2)).exp.mul
    (((Tame.var.add (Tame.const 1)).add (Tame.const 7)).add (Tame.const 5))

omit [Preorder Ω] [Infinite β] in
theorem rate_bounded {x : I} {z : I → ℕ} (a : Fits H (m+8) z x) :
    factor (m+1+2) (Pieces.capacity (H x).G) (widthRate H (m+1) x) ≤ wholeBill_tame.upper (z x) := by
  obtain ⟨l,b,e⟩ := a
  have s := size_bound b e
  have v : z x ≤ wholePurse (z x) := le_max_left ..
  have p : widthRate H (m+1) x ≤ wholePurse (z x) :=
    (monotone_rate (by omega : m+1 ≤ z x) (Nat.add_le_add e s)).trans (le_max_right ..)
  have t := factors (by omega : m+1+2 ≤ wholePurse (z x))
    (size_bound (b.trans v) (e.trans v)) p
  exact (t.trans (le_max_left ..)).trans (wholeBill_tame.dominated (z x))

end TreesOf
#print axioms TreesOf.rate_bounded
end
end SCG.Hardy
