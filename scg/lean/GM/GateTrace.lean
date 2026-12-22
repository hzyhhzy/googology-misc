import GM.GateWalk
import GM.GateOutline
import GM.PivotImage
import GraphMinor.GM19.Section14ac

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open Set Topology GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
open GraphMinor.GM19 GraphMinor.GM19.TangleDatum
namespace Paint.Pivot.Gate
variable {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α : Type} {cap : IsCappedSurface S Shat} {χ : ColourScheme S α}

-- Adapted from GraphMinor/GM19/Section14ac.lean (Trace.outlineData).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
namespace Trace

variable {T : Set S} {Da Db : TangleDatum cap χ} [Nonempty ↥Tᶜ] {sa : GM19.Slice T Da} {sb : GM19.Slice T Db} {ε : Set ↥Tᶜ → Bool} {Φ' : GM19.Frame ↥Tᶜ} {Z : Set ↥Tᶜ}
  {σv : ↥Tᶜ → Set ↥Tᶜ} {σe : Set ↥Tᶜ → Set ↥Tᶜ} {β : Type} {Ω : QuasiOrder β} {ξa : Arm Da.P.Γ → β} {ξb : Arm Db.P.Γ → β} {cola : ↥sa.𝒲 → ℕ → α} {colb : ↥sb.𝒲 → ℕ → α} {a₀ : α} {Ωc : QuasiOrder α}
  (h : Trace sa sb ε Φ' Z σv σe Ω ξa ξb cola colb a₀ Ωc)
include h

theorem image_internal {e : Set ↥Tᶜ} (he : e ∈ (sa.paint ε).E) (hi : Painting.IsInternal e) : Painting.IsInternal (σe e) := by
  refine disjoint_left.mpr fun x hx hxb ↦ ?_
  obtain ⟨C, hC, hxC⟩ := sUnion_cuffs (S := ↥Tᶜ) ▸ hxb
  obtain ⟨y, hy, hyC⟩ := (h.infl.borders_iff e he C hC).mpr ⟨x, hx, hxC⟩
  obtain ⟨W, hW⟩ := sa.exists_wheel ⟨C, hC⟩
  exact disjoint_left.mp hi hy (sa.cf_sub_bd W.2 (hW ▸ hyC))

def edgeMap (_ : Trace sa sb ε Φ' Z σv σe Ω ξa ξb cola colb a₀ Ωc) (e : Set S) : Set S := sb.up (σe (sa.down e))

-- Adapted from GraphMinor/GM19/Section14ac.lean (Trace.step_of_adj).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem step_of_adj {x' u w : ↥Tᶜ} (hx : x' ∈ sa.N) (hu : u ∈ σv x') (hw : w ∈ σv x') (hadj : (sb.paint ε).skAdj.Adj u w) :
    OutStep sb.fr (Slice.Out sa sb σv) (sa.e x') (sb.e u) (sb.e w) := by
  obtain ⟨hne, huV, hwV, c, hc, huc, hwc⟩ := hadj
  refine ⟨⟨x', u, rfl, rfl, hx, hu⟩, ⟨x', w, rfl, rfl, hx, hw⟩, ?_⟩
  by_cases hi : Painting.IsInternal c
  · obtain ⟨-, -, -, -, ht⟩ := sb.internal_up ε hc hi
    have hN : ∀ {y}, y ∈ (sb.paint ε).V → sb.f y.1 ∈ Db.P.Γ.V := fun {y} hy ↦ by
      rw [sb.paint_V] at hy
      obtain ⟨v, hv, ev⟩ := (show sb.e y ∈ Db.P.Γ.hatV cap from hy)
      exact (cap.isEmbedding.injective ev) ▸ hv
    refine .inl ⟨_, _, rfl, rfl, fun e ↦ hne (Subtype.ext (sb.f.injective e)), hN huV, hN hwV, _, (sb.internal_up ε hc hi).1, ht _ huc, ht _ hwc⟩
  · have hb : Painting.IsBorder c := by
      by_contra hn
      exact hi (isInternal_iff_not_border.mpr hn)
    obtain ⟨W, q, hq, rfl⟩ := sb.exists_pos (sb.border_arc ε hc hb)
    rw [sb.tilde_arc] at huc hwc
    rcases huc with rfl | rfl <;> rcases hwc with rfl | rfl
    · exact absurd rfl hne
    · exact .inr ⟨W, q, hq, .inl ⟨sb.e_vx W q, sb.e_vx W (q + 1)⟩⟩
    · exact .inr ⟨W, q, hq, .inr ⟨sb.e_vx W (q + 1), sb.e_vx W q⟩⟩
    · exact absurd rfl hne

theorem outlineData : OutlineData sa.fr sb.fr (sa.wmap sb) (Slice.Out sa sb σv) h.Sym Ω ξa ξb := by
  have hwalk := h.rimWalk
  refine ⟨sa.wmap_bij sb, ?_, hwalk, fun _ _ _ h' ↦ h'.2, fun W hc ↦ (h.last_match W).2.2.2.2.2 hc, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨x, y, rfl, rfl, hx, hy⟩ ⟨x', y', rfl, e, hx', hy'⟩
    obtain rfl := sb.isEmbedding.injective e
    rw [h.out_uniq hx hx' hy hy']
  · rintro _ _ ⟨x, y, rfl, rfl, hx, hy⟩
    refine ⟨?_, hx⟩
    have hV := h.infl.vertex_subset x (by rwa [sa.paint_V]) hy
    rw [sb.paint_V] at hV
    exact hV
  · rintro _ _ ⟨x, y, rfl, rfl, -, -⟩ W hi
    have hr : sb.e y ∈ range sb.e := ⟨y, rfl⟩
    rw [sb.range_e] at hr
    exact hr (mem_iUnion₂.mpr ⟨W.1, W.2, hi⟩)
  · rintro _ _ ⟨x, y, rfl, rfl, -, -⟩ W hi
    have hr : sa.e x ∈ range sa.e := ⟨x, rfl⟩
    rw [sa.range_e] at hr
    exact hr (mem_iUnion₂.mpr ⟨W.1, W.2, hi⟩)
  · intro x hx hoff
    have hr : x ∈ range sa.e := by
      rw [sa.range_e]
      intro hi
      obtain ⟨W, hW, hi⟩ := mem_iUnion₂.mp hi
      exact hoff ⟨W, hW⟩ hi
    obtain ⟨x', rfl⟩ := hr
    have hN : x' ∈ sa.N := hx
    obtain ⟨y, hy⟩ := h.infl.vertex_nonempty x' (by rwa [sa.paint_V])
    exact ⟨sb.e y, x', y, rfl, rfl, hN, hy⟩
  · rintro _ _ _ ⟨x, y, rfl, rfl, hx, hy⟩ ⟨x', y', e, rfl, hx', hy'⟩
    obtain rfl := sa.isEmbedding.injective e
    have hconn := h.infl.vertex_connected x (by rwa [sa.paint_V])
    have hr := hconn ⟨y, hy⟩ ⟨y', hy'⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    exact hr.lift (fun u : ↥(σv x) ↦ sb.e u.1) fun u w hadj ↦ h.step_of_adj hx u.2 w.2 hadj

structure Pass (rot : Pivot χ.Ω3) (u : Set ↥Tᶜ → Spin) (sa : GM19.Slice T Da)
    (sb : GM19.Slice T Db) (ε : Set ↥Tᶜ → Bool)
    (σv : ↥Tᶜ → Set ↥Tᶜ) (σe : Set ↥Tᶜ → Set ↥Tᶜ) : Prop where
  le : ∀ c ∈ (sa.paint ε).E, Painting.IsInternal c →
    χ.unionLE (rot.act (step u c) (Da.P.φ (sa.up c))) (Db.P.φ (sb.up (σe c)))
  ends : ∀ c ∈ (sa.paint ε).E, Painting.IsInternal c →
    let l := rot.word (step u c) (Da.P.φ (sa.up c)) ((sa.paint ε).γ c)
    ∀ i, ∀ (b : i < l.length) (d : i < ((sb.paint ε).γ (σe c)).length),
      ((sb.paint ε).γ (σe c))[i] ∈ σv l[i]

variable {rot : Pivot χ.Ω3} {u : Set ↥Tᶜ → Spin}
  (pass : Pass rot u sa sb ε σv σe)
include pass

-- Adapted from GraphMinor/GM19/Section14ac.lean (Trace.edge_facts).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem edge_facts {e : Set S} (he : e ∈ (coverLoc sa.𝒲 sa.cut.finite sa.cut.disj sa.fr).M.edgeSet) :
    h.edgeMap e ∈ (coverLoc sb.𝒲 sb.cut.finite sb.cut.disj sb.fr).M.edgeSet ∧ (tilde (h.edgeMap e)).ncard = (tilde e).ncard ∧ χ.unionLE ((rot.rep (u ∘ sa.down) Da.P).φ e) (Db.P.φ (h.edgeMap e)) ∧
      ∀ (i : ℕ) (hi : i < ((rot.rep (u ∘ sa.down) Da.P).Γ.γ e).length) (hi' : i < (Db.P.Γ.γ (h.edgeMap e)).length), Slice.Out sa sb σv (cap.emb (Db.P.Γ.γ (h.edgeMap e))[i]) (cap.emb ((rot.rep (u ∘ sa.down) Da.P).Γ.γ e)[i]) := by
  obtain ⟨hE, hint, hup⟩ := sa.down_mem ε he
  have hEb := h.infl.edge_mem _ hE
  have hib := h.image_internal hE hint
  obtain ⟨_, _, n₁, γ₁, -⟩ := sa.internal_up ε hE hint
  obtain ⟨c₂, _, n₂, γ₂, -⟩ := sb.internal_up ε hEb hib
  rw [hup] at n₁ γ₁
  have eq : step (u ∘ sa.down) e = step u (sa.down e) := by
    simp only [step,n₁,Function.comp_apply]
  let l := rot.word (step u (sa.down e)) (Da.P.φ (sa.up (sa.down e))) ((sa.paint ε).γ (sa.down e))
  have a : (rot.rep (u ∘ sa.down) Da.P).Γ.γ e = l.map (fun x => sa.f x.1) := by
    unfold l
    rw [γ,eq,hup,γ₁,map_word]
  refine ⟨sb.up_mem_M c₂, ?_, ?_, fun i hi hi' ↦ ?_⟩
  · change (tilde (sb.up _)).ncard = _
    rw [n₂,h.infl.edge_size _ hE,n₁]
  · have w := pass.le _ hE hint
    rw [hup] at w
    rw [φ,eq]
    exact w
  have hl₁ : i < l.length := by
    rw [a] at hi
    simpa using hi
  have hl₂ : i < ((sb.paint ε).γ (σe (sa.down e))).length := by
    have hi'' : i < (Db.P.Γ.γ (sb.up (σe (sa.down e)))).length := hi'
    rw [γ₂] at hi''
    simpa using hi''
  have hy := pass.ends _ hE hint i hl₁ hl₂
  have hmem : l[i] ∈ sa.N := by
    rw [← sa.paint_V ε]
    refine (sa.paint ε).tilde_subset_V hE ?_
    rw [← (sa.paint ε).γ_set _ hE]
    exact Motion.mem.mp (List.getElem_mem hl₁)
  refine ⟨l[i], _, ?_, ?_, hmem, hy⟩
  · change _ = cap.emb (sa.f _)
    congr 1
    simp only [a,List.getElem_map]
  · change _ = cap.emb (sb.f _)
    congr 1
    change (Db.P.Γ.γ (sb.up (σe (sa.down e))))[i] = _
    simp only [γ₂,List.getElem_map]

-- Adapted from GraphMinor/GM19/Section14ac.lean (Trace.exists_outline).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem exists_outline (hd : χ.IsDisjoint) : ∃ τ : Arm Da.P.Γ → Arm Db.P.Γ,
    Pivot.Outline rot (u ∘ sa.down) (⟨hd, Da.P, coverLoc sa.𝒲 sa.cut.finite sa.cut.disj sa.fr⟩ : Place χ) ⟨hd, Db.P, coverLoc sb.𝒲 sb.cut.finite sb.cut.disj sb.fr⟩ τ ∧
      ∀ A ∈ (coverLoc sa.𝒲 sa.cut.finite sa.cut.disj sa.fr).arms, Ω.le (ξa A) (ξb (τ A)) := by
  refine create h.outlineData hd sa.cut.finite sa.cut.disj sb.cut.finite sb.cut.disj h.edgeMap (fun e he ↦ (h.edge_facts pass he).1) (fun e he ↦ (h.edge_facts pass he).2.1) ?_ (fun e he i hi hi' ↦ (h.edge_facts pass he).2.2.2 i hi hi') (fun e he ↦ (h.edge_facts pass he).2.2.1)
  intro e he e' he' heq
  obtain ⟨hE, -, hup⟩ := sa.down_mem ε he
  obtain ⟨hE', -, hup'⟩ := sa.down_mem ε he'
  have h₁ := sb.up_inj heq
  have h₂ := h.infl.edge_injOn hE hE' h₁
  rw [← hup, ← hup', h₂]

#print axioms exists_outline
end Trace

end Paint.Pivot.Gate

end
end SCG.GMT
