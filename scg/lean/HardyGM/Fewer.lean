import HardyGM.Simpler
import GraphMinor.GM19.CapModel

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

variable {Kc : GM19.Drawing S} [Nonempty α]

-- Adapted from GraphMinor/GM19/Section5oProved.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
theorem cross (hcross : IsCrossLine χ.Φ x.Γ n Kc)
    (ih : Local cap rot C M u₀ F n (sheets χ.Φ.V.ncard n)) :
    Check (target C Kc) rot.flex M u₀ (nextFee F χ.Φ.V.ncard n) := by
  let A := available C
  have vn : Kc.V.ncard ≤ n := (Nat.le_add_right ..).trans hcross.size
  let a₀ := Classical.arbitrary α
  have hS := χ.isSurface
  have := χ.connected
  obtain ⟨s, t, hst, hbd, hl, hne⟩ := hcross.line
  obtain ⟨Y, tY, t2Y, ψ, hY, hcY, hψ, hsheet, a, b, c, h₁, h₂⟩ := exists_cross_cut hS hst hbd hl hne
  let y₀ : Y := Classical.arbitrary Y
  have hF := hcross.feature
  let ψ₁ : connectedComponent y₀ → S := fun x ↦ ψ x.1
  have : Nonempty (connectedComponent y₀) := ⟨⟨y₀, mem_connectedComponent⟩⟩
  have D : ∀ x : within Kc A, FrameData χ.Φ x.val.Γ Kc ψ₁ := fun q ↦
    frameData_of_cut hS q.val.fits q.2.2.1 hcross.lines hY hψ hsheet y₀
  have hAn : ∀ x : within Kc A, IsAnchored x.val.Γ Kc := by
    intro q
    have u : s ∈ Kc.U ∩ bd S := hbd ▸ mem_insert _ _
    have w : t ∈ Kc.U ∩ bd S := hbd ▸ mem_insert_of_mem _ rfl
    exact isAnchored_of_line hl (q.2.2.1 ⟨q.val.Γ.bd_subset u.2,u.1⟩).1
      (q.2.2.1 ⟨q.val.Γ.bd_subset w.2,w.1⟩).1
  have hC : IsCover Kc (fun _ : Unit ↦ ψ₁) := by
    refine ⟨fun x ↦ ?_, fun _ _ x y hxy hoff ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := hψ.2.1 x
      exact ⟨(), ⟨y, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩, rfl⟩
    · have : x.1 = y.1 := hψ.2.2.1 hoff (fun hK' ↦ hoff (hxy ▸ hK')) hxy
      exact congrArg (Sigma.mk ()) (Subtype.ext this)
  have copies' := copies hF hcross.size hY hψ
  have w : SheetBound ψ₁ (sheets χ.Φ.V.ncard n) := copies'.uniform (connectedComponent y₀)
  have l : Nat.card Unit ≤ sheets χ.Φ.V.ncard n := by simp [sheets]
  refine fun {j Q} f => Check.more (C := target C Kc) (R := rot.flex)
    (target_price (K := Kc) (C := C) (rot := rot) (fun p => ?_)) (glue_less vn) f
  refine fun g => glue (rot := rot) (C := C) (Y := fun _ : Unit => connectedComponent y₀)
    hF a₀ hC p (fun _ => D) hAn l (fun _ => w) ?_ g
  intro _ flip test
  have frag := (D p).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩,⟨hh⟩,hlt⟩ := capped_fragment cap frag.isSurface frag.connected h₁ h₂
  refine ih Kc _ hF vn w p D hAn a₀ flip test cap₁ (Or.inr ⟨difficulty_same hh,hlt,?_⟩)
  intro o
  exact isOrientable_of_homeo h₁.some (modelOrientation a b c
    (isOrientable_of_homeo h₂.some.symm (isOrientable_of_homeo (homeoComponent y₀) o)))

end PaintCost
#print axioms PaintCost.cross
end
end SCG.Hardy
