import GM.Marked

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

def above (A : Motion Ω) : Motion (WithBot Ω) where
  active _ := True
  act p x := WithBot.map (A.act p) x
  one := by
    intro x
    cases x with
    | bot => rfl
    | coe x => exact congrArg WithBot.some (A.one x)
  comp := by
    intro p u x
    cases x with
    | bot => rfl
    | coe x => exact congrArg WithBot.some (A.comp p u x)
  stays := fun _ _ => Iff.rfl
  still := fun _ _ k => False.elim (k trivial)

theorem above_compat (h : A.Compatible (· ≤ ·)) : (above A).Compatible (· ≤ ·) := by
  intro x y g
  refine ⟨Iff.rfl,fun p => ?_⟩
  cases x with
  | bot => exact bot_le
  | coe x =>
    cases y with
    | bot => exact (WithBot.not_coe_le_bot x g).elim
    | coe y => exact WithBot.coe_le_coe.mpr ((h _ _ (WithBot.coe_le_coe.mp g)).2 p)

theorem bottom_wqo [WellQuasiOrderedLE Ω] : WellQuasiOrderedLE (WithBot Ω) := by
  refine ⟨fun f => ?_⟩
  by_cases r : ∃ i, f i = ⊥
  · obtain ⟨i,k⟩ := r
    exact ⟨i,i+1,Nat.lt_succ_self i,k ▸ (bot_le : (⊥ : WithBot Ω) ≤ f (i+1))⟩
  have z : ∀ i, ∃ x : Ω, ↑x = f i := fun i => WithBot.ne_bot_iff_exists.mp
    (fun g => r ⟨i,g⟩)
  choose u hu using z
  obtain ⟨i,k,a,h⟩ := wellQuasiOrdered_le u
  exact ⟨i,k,a,by rw [← hu,← hu]; exact WithBot.coe_le_coe.mpr h⟩

theorem bottom_paid (y : Paid highCharge Y (· ≤ ·)) : Paid highCharge Y.bottom (· ≤ ·) := by
  have h := y.sum (Paid.finite y.vis (allOf P Unit) Eq (fun _ => rfl))
  apply h.represent (fun x a => Sum.elim WithBot.some (fun _ => (⊥ : WithBot Ω)) a = x)
  · intro s x g
    cases x with
    | bot => exact ⟨.inr (),trivial,rfl⟩
    | coe z => exact ⟨.inl z,g z rfl,rfl⟩
  rintro _ _ _ _ rfl rfl (u|_)
  · exact WithBot.coe_le_coe.mpr u
  exact bot_le

theorem Offer.above (o : Offer A Y U) : Offer (Marked.above A) Y.bottom U.bottom := by
  refine ⟨above_compat o.compat, bottom_paid o.paid,
    ⟨o.meter.some.bottom (SCG.Buchholz.Ω_principal _) (SCG.Buchholz.one_lt_k 2)⟩,fun _ _ _ => trivial,?_⟩
  intro s x v
  cases x with
  | bot =>
    refine ⟨Equiv.swap 0 1,Or.inl rfl,?_⟩
    exact fun x u => False.elim (WithBot.coe_ne_bot u)
  | coe x =>
    obtain ⟨p,b,k⟩ := o.swap _ _ (v x rfl)
    refine ⟨p,b,fun z e => ?_⟩
    have u : z = A.act p x := WithBot.coe_inj.mp e
    exact u.symm ▸ k

#print axioms Offer.above

end Marked

end Halls

end
end SCG.GMT
