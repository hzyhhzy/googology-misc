import GM.ArmMatch
import GM.PivotPlaces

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

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}
variable {n : ℕ} {πL : Place χ → List S} {X Y : Place χ}
  {x y : Labelled χ β}
open Topology

def SubMatch (M : Pivot χ.Ω3) (πL : Place χ → List S) (X Y : Place χ) :=
  ∃ t σv σe, IsSubInflationIn (M.rep t X.P).Γ X.L.M Y.P.Γ σv σe ∧
      (∀ v ∈ X.L.M.vertexSet, σv v ⊆ Y.L.M.vertexSet) ∧
      (∀ e ∈ X.L.M.edgeSet, σe e ∈ Y.L.M.edgeSet ∧
        χ.unionLE ((M.rep t X.P).φ e) (Y.P.φ (σe e))) ∧
      (πL X).length = (πL Y).length ∧
      ∀ (h : ℕ) (_ : h < (πL X).length) (_ : h < (πL Y).length),
        (πL Y)[h] ∈ σv (πL X)[h]

open Paint.ArmCodes

-- Adapted from GraphMinor/GM19/Section9e.lean (theorem_9_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem restore (a : Listed πL n x.place) (b : Listed πL n y.place)
    (u : SubMatch M πL x.place y.place) (w : matchArms Ω πL n x y) : outline M Ω x y := by
  obtain ⟨t,σv,σe,hinf,hV,hE,hlenπ,hroots⟩ := u
  obtain ⟨τ,hτmem,hinj,hcode,hle⟩ := w
  have hdisj : ∀ {z v v'}, v ∈ x.place.L.M.vertexSet →
      v' ∈ x.place.L.M.vertexSet → z ∈ σv v → z ∈ σv v' → v = v' := by
    intro z v v' hv hv' hx hx'
    by_contra hne
    exact disjoint_left.1 (hinf.vertex_disjoint v hv v' hv' hne) hx hx'
  have hmaps : ∀ A ∈ x.place.L.arms,
      A.π.map (fun v ↦ toFin n ((πL x.place).idxOf v)) =
        (τ A).π.map fun v ↦ toFin n ((πL y.place).idxOf v) := by
    intro A hA
    have h := congrArg Subtype.val (hcode A hA)
    have hl₁ : A.π.length ≤ n := (len a A hA).trans (a.1)
    have hl₂ : (τ A).π.length ≤ n := (len b _ (hτmem A hA)).trans (b.1)
    simp only [ArmCodes.code] at h
    rwa [List.take_of_length_le (by simpa using hl₁),
      List.take_of_length_le (by simpa using hl₂)] at h
  have hlenτ : ∀ A ∈ x.place.L.arms, (τ A).π.length = A.π.length := by
    intro A hA
    simpa using (congrArg List.length (hmaps A hA)).symm
  have hterm : ∀ A ∈ x.place.L.arms, ∀ (s : ℕ) (h₁ : s < A.π.length) (h₂ : s < (τ A).π.length),
      (τ A).π[s] ∈ σv A.π[s] := by
    intro A hA s h₁ h₂
    have h := List.getElem_of_eq (hmaps A hA) (i := s) (by simpa using h₁)
    rw [List.getElem_map, List.getElem_map] at h
    have hv₁ := List.getElem_mem h₁
    have hv₂ := List.getElem_mem h₂
    have hp₁ := idx a A hA _ hv₁
    have hp₂ := idx b _ (hτmem A hA) _ hv₂
    have hn₁ := a.1
    have hn₂ := b.1
    have hval : (πL x.place).idxOf A.π[s] = (πL y.place).idxOf (τ A).π[s] := by
      have h' := congrArg Fin.val h
      simp only [toFin] at h'
      omega
    have hr := hroots _ hp₁ (by rw [← hlenπ]; exact hp₁)
    rw [List.getElem_idxOf hp₁] at hr
    simp only [hval, List.getElem_idxOf hp₂] at hr
    exact hr
  refine ⟨t,τ, ⟨hτmem, hinj, σv, σe, hinf, fun e he ↦ (hE e he).1,
    fun A hA ↦ ⟨hlenτ A hA, hterm A hA⟩, fun A hA v hv ↦ ?_, fun e he ↦ (hE e he).2⟩,
    hle⟩
  · have hfin : (σv v ∩ (τ A).V).Finite :=
      (y.place.P.Γ.finite_V.subset (hinf.vertex_subset v hv)).subset inter_subset_left
    refine (ncard_le_one hfin).2 ?_
    rintro x ⟨hx, hxV⟩ y ⟨hy, hyV⟩
    have hτA := hτmem A hA
    have hxπ := RootedLocation.mem_π_of_M hτA (hV v hv hx) hxV
    have hyπ := RootedLocation.mem_π_of_M hτA (hV v hv hy) hyV
    obtain ⟨s, hs', rfl⟩ := List.mem_iff_getElem.1 hxπ
    obtain ⟨t, ht', rfl⟩ := List.mem_iff_getElem.1 hyπ
    have hs : s < A.π.length := by rw [← hlenτ A hA]; exact hs'
    have ht : t < A.π.length := by rw [← hlenτ A hA]; exact ht'
    have h₁ := hdisj hv (RootedLocation.π_mem_M hA (List.getElem_mem hs)) hx (hterm A hA s hs hs')
    have h₂ := hdisj hv (RootedLocation.π_mem_M hA (List.getElem_mem ht)) hy (hterm A hA t ht ht')
    have hst : s = t := (List.Nodup.getElem_inj_iff A.π_nodup).1 (h₁.symm.trans h₂)
    subst hst
    rfl



theorem priced_submatch (h : Paid b0 L (SubMatch M πL))
    (g : ∀ s x, L.on s x → Listed πL n x) : Priced M b0 L := by
  intro k Q f β Ω Z z
  have u := ArmCodes.pay (L := L.pull f) z πL n
  refine ((h.pull f).product u).rename (f := fun x => (x.place,x)) (fun _ _ a => ⟨a.1,a⟩) ?_
  exact fun _ _ _ a b e => restore (g _ _ a.1) (g _ _ b.1) e.1 e.2

#print axioms priced_submatch
end Pivot

end Paint

end
end SCG.GMT
