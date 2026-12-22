import GM.NarrowRoll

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

open GM20.Thin
variable {A : Motion Ω} {U : Family P Ω} {q : Ω} {N : ℕ} {Γ Γ' : GM20.Painting S}
  {φ : Set S → Ω} {L L' : Set S → Set S} {v : S → Set S} {g : Set S → Set S}

structure Plan (Y U : Family P Ω) (s : P.Pt) (N : ℕ) (q : Ω) (Γ : GM20.Painting S)
    (φ : Set S → Ω) : Prop where
  all : ∀ e ∈ Γ.C, Y.on s (φ e)
  inner : ∀ e ∈ Γ.C, ¬GM20.Painting.IsBorder e → q ≤ φ e ∨ (tilde e).ncard = 3 ∧ U.on s (φ e)
  rare : ∀ f : Fin N → Set S, Function.Injective f →
    (∀ i, f i ∈ Γ.C ∧ ¬GM20.Painting.IsBorder (f i) ∧ q ≤ φ (f i)) → False

theorem Plan.compress [T2Space S] (u : Plan Y U s N q Γ φ) (a : IsChordData Γ L) :
    Paint.Bare.Plan Y U s N q (GM20.Thin.painting Γ L a) (φ ∘ back Γ L) := by
  have k : ∀ c ∈ Γ.C, GM19.Painting.IsInternal (τ L c) → ¬GM20.Painting.IsBorder c := by
    intro c m i
    rw [GM19.Painting.IsInternal,disjoint_iff_inter_eq_empty,← inter_bd a m] at i
    exact not_nonempty_iff_eq_empty.mpr i
  constructor
  · intro e m
    rw [painting_E] at m
    obtain ⟨c,h,rfl⟩ := m
    rw [Function.comp_apply,back_τ a h]
    exact u.all _ h
  · intro e m i
    rw [painting_E] at m
    obtain ⟨c,h,rfl⟩ := m
    rw [Function.comp_apply,back_τ a h,tilde_τ a h]
    exact u.inner _ h (k _ h i)
  intro f z b
  have w : ∀ i, ∃ c ∈ Γ.C, τ L c = f i := by
    intro i
    have m := (b i).1
    rwa [painting_E] at m
  choose g m r using w
  apply u.rare g (fun i j e => z ((r i).symm.trans ((congrArg (τ L) e).trans (r j))))
  intro i
  have d := (b i).2
  rw [← r i,Function.comp_apply,back_τ a (m i)] at d
  exact ⟨m i,k _ (m i) d.1,d.2⟩

-- Adapted from GraphMinor/GM20/Section8b.lean (theorem_8_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

/-- GM XX (8.1), allowing rotations at full-capacity ternary cells. -/
theorem narrow_sharp [WellQuasiOrderedLE Ω] (hS : IsSurface S) (hc : ConnectedSpace S)
    (y : Paint.Bare.Core Y U) (b : Paint.Bare.Action A U q)
    (Γ : I → GM20.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s i, D.on s i → Plan Y U s N q (Γ i) (φ i))
    (l : ∀ i, (Γ i).IsThreeConnected) : Paid highCharge D (loose A Γ φ) := by
  have : T2Space S := hS.2.1
  choose L hL using fun i => exists_chordData (Γ i)
  let p i := (Γ i).C.Nonempty
  apply Paid.casesOf p
  · let Γ' (i : Subtype p) := GM20.Thin.painting (Γ i.val) (L i.val) (hL i.val)
    let φ' (i : Subtype p) (e : Set S) := φ i.val (back (Γ i.val) (L i.val) e)
    have z : Paid highCharge (D.cut p) (Paint.Bare.loose A Γ' φ') :=
      Paint.Bare.sharp hS hc y b Γ' φ'
        (fun s i m => (u _ i.val m).compress (hL _))
        (fun i => isInternallyThreeConnected hS (hL _) (l _) i.property)
    apply z.rename (f := id) (fun _ _ h => h)
    rintro s i j _ _ ⟨t,v,e,o,g⟩
    refine ⟨_,v,_,transfer_roll A t (φ i.val) (hL _) (hL _) o,fun c hc => ?_⟩
    have h := g (τ (L i.val) c) (by unfold Γ'; rw [painting_E]; exact ⟨_,hc,rfl⟩)
    simp only [Paint.Bare.act, Paint.Pivot.step,φ', id, tilde_τ (hL i.val) hc,
      back_τ (hL i.val) hc,Function.comp_apply] at h ⊢
    exact h
  have : Nonempty S := hc.toNonempty
  apply (naturals y.full.vis).rename (f := fun i => (Γ i.val).N.ncard) (fun _ _ _ => trivial)
  intro s i j _ _ a
  have m := Set.not_nonempty_iff_eq_empty.mp i.property
  obtain ⟨v,r⟩ := isLinearInflation_of_empty m (Set.not_nonempty_iff_eq_empty.mp j.property) a
  exact ⟨fun _ => 1,v,id,by rw [tilt_one]; exact r,fun _ h => False.elim (m ▸ h : _ ∈ (∅ : Set (Set S)))⟩

#print axioms narrow_sharp

end Halls

end
end SCG.GMT
