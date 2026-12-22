import GM.MarkedSpots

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

open Siding (Scheme)

abbrev colour (A : Motion Ω) := A.plus (WithBot Ω)

theorem pin_iff (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) (e : β) :
    pin Ω ≤ ((colour A).roll t (mark J R)).φ e ↔ e ∉ J := by
  rw [Motion.φ]
  by_cases g : e ∈ J
  · rw [mark_in _ g]
    change DisjointUnionLE (Sum.inr (⊥ : WithBot Ω)) (Sum.inl (A.act (t e) (R.φ e))) ↔ _
    exact ⟨fun h => (by cases h),fun h => False.elim (h g)⟩
  rw [mark_out _ g]
  exact ⟨fun _ => g,fun _ => DisjointUnionLE.inr bot_le⟩

theorem pick (B : Side X F (mark J R)) (d : Spots B.Γ B.h.cell J N)
    (u : Valid A Y U s R J) : ∃ t : β → Spin,
    ∃ C : Side X F ((colour A).roll t (mark J R)),
      Scheme (paints Y U) (line U (WithBot Ω)) s (N+1) (pin Ω) C := by
  choose! v r using u.2
  obtain ⟨t,g⟩ := Siding.exists_position B (v ∘ B.h.cell)
  refine ⟨t,Siding.side (colour A) 2 g,?_,?_,?_⟩
  · intro e k
    have i : e ∈ (mark J R).G.edgeSet := k
    have m := u.1 _ k
    obtain ⟨c,b,rfl⟩ := B.h.cell_bijOn.surjOn i
    rw [Motion.φ]
    by_cases a : B.h.cell c ∈ J
    · rw [mark_in _ a,g c b]
      change (extra Y U).on s
        (A.act (Paint.Pivot.step (v ∘ B.h.cell) c) (R.φ (B.h.cell c)))
      unfold Paint.Pivot.step
      split
      · exact Or.inr (r _ a)
      rw [A.one]
      exact Or.inl m
    rw [mark_out _ a]
    intro x hx
    exact (WithBot.coe_inj.mp hx).symm ▸ m
  · intro c b k
    change pin Ω ≤ ((colour A).roll t (mark J R)).φ (B.h.cell c) ∨
      (tilde c).ncard = 3 ∧ (line U (WithBot Ω)).on s
        (((colour A).roll t (mark J R)).φ (B.h.cell c))
    rw [pin_iff]
    by_cases a : B.h.cell c ∈ J
    · have n := d.three _ b k a
      right
      rw [Motion.φ,mark_in _ a,g c b,Paint.Pivot.use _ n]
      exact ⟨n,_,r _ a,trivial,rfl⟩
    exact Or.inl a
  intro f i y
  exact d.rare B.h.cell_bijOn.injOn f i fun k =>
    ⟨(y k).1,(y k).2.1,(pin_iff A t R _).mp (y k).2.2⟩

#print axioms pick

end Marked

end Halls

end
end SCG.GMT
