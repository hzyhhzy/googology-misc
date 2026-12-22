import GM.GuestLow
import GM.GuestFewer
import GM.GuestRep
import GM.GuestRepair
import GM.PinStep

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}


namespace Pivot.Guests
open Pins
variable {rot : Pivot χ.Ω3} {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)}

open Topology GM10 GM11 GM19.TangleDatum
variable [T2Space S] [T2Space Shat]

-- Adapted from GraphMinor/GM19/Section15b.lean (exists_isolating).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem step [Infinite α] (hd : χ.IsDisjoint) (ph : Stage rot cap T A (q::v) N)
    (ih : Earlier N v.length) :
    Paid highCharge (T.accepted A) rot.flex := by
  let B := 5^(2*N+2)*4
  have pos : 1 ≤ 5^(2*N) := by exact Nat.one_le_pow _ _ (by decide)
  have bb : B = 100 * 5^(2*N) := by unfold B; rw [pow_add]; ring
  have l := ph.equip.legal q (List.mem_cons_self ..)
  obtain ⟨A₁,g₁,j₁⟩ := rep_repair ph (Visible.high _) hd (B+1)
  obtain ⟨A₂,g₂,j₂⟩ := dist_repair ph (Visible.high _) hd ph.cls (B-1)
  obtain ⟨A₃,g₃,j₃⟩ := repair (cap := cap) hd ph.cls l ph.guard ph.count
    ph.equip ih (kind l) N 4 le_rfl
  let L := plus (plus A₁ A₂) A₃
  have g : Good rot highCharge L := (g₁.plus g₂).plus g₃
  obtain ⟨n,r⟩ := rot.radius cap
  let M := max B n
  let F := (T.accepted A).subset (Wide cap M)
  have w : Paid highCharge F rot.loose := by
    refine settled_bound (F := F) (cap := cap) (L := L) hd (show 1 ≤ B+1 by omega)
      ph.equip.funded.supply g.static g.cost (fun _ _ a => Palette.coloured _ a.1.2) ?_
    rintro s z ⟨p,r₀,i,c⟩
    let t := (nonempty_tieBreaker r₀).some
    refine ⟨r₀,t,?_⟩
    intro o 𝒯 a b
    let d : TangleDatum cap χ := ⟨z,r₀,t,o,𝒯,a⟩
    have r1 : (B : ℕ∞) < Painting.rep d.rad := lt_of_le_of_lt
      (Nat.cast_le.mpr (le_max_left _ _)) i
    have r2 : (B : ℕ∞) < Painting.dist d.rad := lt_of_le_of_lt
      (Nat.cast_le.mpr (le_max_left _ _)) c
    have bo : B + 1 ≤ d.ord := b
    by_cases h : d.rep < B+1
    · obtain ⟨K,u,m⟩ := j₁ s d p ⟨(Order.add_one_le_of_lt r1).trans' (by norm_cast),
        bo,h,two_mul_le_of_lt r2 (by omega)⟩
      exact ⟨K,Or.inl (Or.inl m),u⟩
    by_cases h2 : d.IsFlawedInDistance B
    · have k : distanceFlaw (B-1) d := by
        unfold distanceFlaw
        rwa [show B-1+1 = B by omega]
      obtain ⟨K,u,m⟩ := j₂ s d p k
      exact ⟨K,Or.inl (Or.inr m),u.mono (by omega) bo⟩
    have rare : Few N q d.P := ph.count z p.1 _ (List.mem_cons_self ..)
    have hg : B < d.rep := by omega
    obtain ⟨K,u,m⟩ := j₃ s d p ⟨hg,two_mul_lt_of_lt r2 (by change B+2 < 2*B+2; omega),
      h2,rare.noMatch 4⟩
    exact ⟨K,Or.inr m,u.mono (by omega) bo⟩
  have k : Paid highCharge F rot.flex := by
    refine w.rename (f := id) (fun _ _ h => h) ?_
    rintro s x y ⟨_,u,i,c⟩ _ h
    have b : (n : ℕ∞) ≤ (M : ℕ∞) := Nat.cast_le.mpr (le_max_right _ _)
    exact r x ⟨u,b.trans_lt i,b.trans_lt c⟩ y h
  exact Paid.split k (low_bound ph (Visible.high _) ph.cls M) (Wide cap M)
    (fun _ _ d i => ⟨d,i⟩) (fun _ _ d i => ⟨d,i⟩)

#print axioms step

end Pivot.Guests

end Paint

end
end SCG.GMT
