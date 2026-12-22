import GM.Double
import GM.Phase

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
-- Adapted from GraphMinor/GM19/Section4b.lean (theorem_4_2_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem Turn.direct (χ : ColourScheme S α) :
    ∃ (B : ColouredPainting χ → Set S → Prop)
      (hB : ∀ p e, B p e → (tilde e).ncard = 3),
      Together (Set.range fun p : ColouredPainting χ => p.orient (B p) (hB p)) := by
  classical
  by_cases hor : IsOrientableSurface S
  · obtain ⟨ω⟩ := hor
    let B : ColouredPainting χ → Set S → Prop := fun p e ↦ e ∈ p.Γ.E ∧ (tilde e).ncard = 3 ∧
      ∃ a b c, p.Γ.γ e = [a,b,c] ∧ ¬ω.pos (closure e) a b c
    have hB : ∀ p e, B p e → (tilde e).ncard = 3 := fun _ _ h => h.2.1
    refine ⟨B,hB,Or.inr ⟨ω,?_⟩⟩
    rintro _ ⟨p,rfl⟩ e he h3 a b c habc
    have he' : e ∈ p.Γ.E := he
    have hγ : (p.orient (B p) (hB p)).Γ.γ e =
        if B p e then swapTail (p.Γ.γ e) else p.Γ.γ e := by
      by_cases hb : B p e
      · rw [ite_eq_left hb]
        exact ite_eq_left hb
      · rw [ite_eq_right hb]
        exact ite_eq_right hb
    obtain ⟨x, y, z, hxyz⟩ := p.Γ.exists_three he' h3
    have hnd := p.Γ.γ_nodup e he'
    have hset := p.Γ.γ_set e he'
    rw [hxyz] at hnd hset
    have hbdry : tilde e ⊆ discBd (closure e) := by
      rcases p.Γ.edge_shape e he' with h | h
      · have := h.1
        omega
      · exact h.2.2.2
    have hdisc : IsClosedDisc (closure e) := by
      rcases p.Γ.edge_shape e he' with h | h
      · have := h.1
        omega
      · exact h.2.2.1
    have hx : x ∈ tilde e := by rw [← hset]; simp
    have hy : y ∈ tilde e := by rw [← hset]; simp
    have hz : z ∈ tilde e := by rw [← hset]; simp
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    by_cases hb : B p e
    · rw [hγ, ite_eq_left hb, hxyz] at habc
      simp only [swapTail, List.cons.injEq, and_true] at habc
      obtain ⟨rfl, rfl, rfl⟩ := habc
      obtain ⟨_, _, a', b', c', habc', hneg⟩ := hb
      rw [hxyz] at habc'
      simp only [List.cons.injEq, and_true] at habc'
      obtain ⟨rfl, rfl, rfl⟩ := habc'
      exact (ω.pos_or hdisc (hbdry hx) (hbdry hy) (hbdry hz) hnd.1.1 hnd.1.2 hnd.2).resolve_left hneg
    · rw [hγ, ite_eq_right hb, hxyz] at habc
      simp only [List.cons.injEq, and_true] at habc
      obtain ⟨rfl, rfl, rfl⟩ := habc
      by_contra hneg
      exact hb ⟨he', h3, x, y, z, hxyz, hneg⟩
  exact ⟨fun _ _ => False,fun _ _ h => h.elim,Or.inl hor⟩

theorem Turn.unrestricted
    (h : ∀ A, Together A → Light ((adjust T).accepted A) linear) :
    Light (T.accepted Set.univ) linear := by
  obtain ⟨B,z,v⟩ := direct χ
  obtain ⟨r,l⟩ := h _ v
  refine ⟨r.map (fun p : ColouredPainting χ => p.orient (B p) (z p)) ?_ ?_,l⟩
  · exact fun s x k => ⟨Set.mem_range_self x,allowed (z x) k.2⟩
  rintro s x y _ _ ⟨a,b,g⟩
  exact ⟨a,b,g.of_orient⟩

theorem Phase.any (p : Phase m cap f) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (h : IsSimplerThan Shat' Shat) :
    Light ((T'.pull f).accepted Set.univ) linear := by
  refine Turn.unrestricted (fun A g => ?_)
  exact p.simple (Turn.account n) c h le_rfl g

#print axioms Phase.any

end Paint

end
end SCG.GMT
