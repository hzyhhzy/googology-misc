import GM.NoTwo
import GraphMinor.Wagner.TripodDeg3

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Wagner
-- Adapted from GraphMinor/Wagner/TripodDeg3.lean (hasK33Subdiv_of_deg3).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Retain the third branch vertex as the distinguished root.

section
variable {γ : Type*} {K : SimpleGraph γ} {R : Set γ}
theorem rooted_tripod {a w b c : γ} (hL : [a, w, b].Nodup)
    (hN : ∀ y, K.Adj w y ↔ y = a ∨ y = b ∨ y = c) (T : Tripod K R {x | x ∈ [a, w, b]}) :
    ∃ t : Theta K, t.z = w := by
  classical
  -- The three ends `t k` are the three vertices `a`, `w`, `b`.
  have hcov : ∀ x ∈ ({x | x ∈ [a, w, b]} : Set γ), ∃ k, T.t k = x := by
    have hsub : Finset.univ.image T.t ⊆ [a, w, b].toFinset := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (T.ht k)
    have hcard : [a, w, b].toFinset.card ≤ (Finset.univ.image T.t).card := by
      rw [List.toFinset_card_of_nodup hL, Finset.card_image_of_injective _ T.t_inj]
      simp
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro x hx
    have : x ∈ Finset.univ.image T.t := by
      rw [heq]
      exact List.mem_toFinset.mpr hx
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp this
    exact ⟨k, hk⟩
  obtain ⟨j, hj⟩ := hcov w (by simp)
  have hadj : ∀ i, i ≠ j → K.Adj (T.t j) (T.t i) := by
    intro i hij
    rw [hj, hN]
    have hti : T.t i ∈ [a, w, b] := T.ht i
    have htw : T.t i ≠ w := fun h => hij (T.t_inj (h.trans hj.symm))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hti
    rcases hti with h | h | h
    · exact Or.inl h
    · exact (htw h).elim
    · exact Or.inr (Or.inl h)
  -- The redirecting path ending at `w` has an edge.
  have hrj : T.r j ≠ [] := by
    intro hr
    have hts : T.t j = T.s j := by
      have hlast := (T.hq j).2.2.2.2
      rw [hr] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast.symm
    -- The two neighbours of `s j` on its path.
    set l₁ := T.u :: T.pre j with hl₁
    have e : T.u :: T.pre j ++ T.s j :: T.post j ++ [T.v] =
        l₁ ++ T.s j :: (T.post j ++ [T.v]) := by simp [hl₁]
    have hnd := (T.hp j).1
    have hch := (T.hp j).2.1
    rw [e] at hnd hch
    have hl₁ne : l₁ ≠ [] := by simp [hl₁]
    have hl₃ne : T.post j ++ [T.v] ≠ [] := by simp
    set p := l₁.getLast hl₁ne with hp
    set q := (T.post j ++ [T.v]).head hl₃ne with hq
    have hpmem : p ∈ l₁ := List.getLast_mem hl₁ne
    have hqmem : q ∈ T.post j ++ [T.v] := List.head_mem hl₃ne
    have hps : K.Adj p (T.s j) := by
      have := (List.isChain_append.mp hch).2.2
      exact this p (by rw [List.getLast?_eq_some_getLast hl₁ne]; rfl) (T.s j) rfl
    have hsq : K.Adj (T.s j) q := by
      have := List.isChain_cons.mp (List.isChain_append.mp hch).2.1
      exact this.1 q (by rw [List.head?_eq_some_head hl₃ne]; rfl)
    have hdis := (List.nodup_append.mp hnd).2.2
    have hpq : p ≠ q := hdis p hpmem q (List.mem_cons_of_mem _ hqmem)
    -- Neither neighbour lies in `Ω`, so both are `c`.
    have hPj : ∀ y, y ∈ l₁ ∨ y ∈ T.post j ++ [T.v] →
        y ∈ T.u :: T.pre j ++ T.s j :: T.post j ++ [T.v] := by
      intro y hy
      rw [e]
      rcases hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have hps' : p ≠ T.s j := hdis p hpmem (T.s j) List.mem_cons_self
    have hqs' : q ≠ T.s j := by
      have := (List.nodup_append.mp hnd).2.1
      exact fun h => (List.nodup_cons.mp this).1 (h ▸ hqmem)
    have hc : ∀ y, K.Adj (T.s j) y → y ≠ T.s j →
        y ∈ T.u :: T.pre j ++ T.s j :: T.post j ++ [T.v] → y = c := by
      intro y hy hys hyP
      rw [← hts, hj, hN] at hy
      rcases hy with rfl | rfl | h
      · exact (hys (T.eq_s_of_mem_P hcov hyP (by simp))).elim
      · exact (hys (T.eq_s_of_mem_P hcov hyP (by simp))).elim
      · exact h
    exact hpq ((hc p hps.symm hps' (hPj p (Or.inl hpmem))).trans
      (hc q hsq hqs' (hPj q (Or.inr hqmem))).symm)
  exact ⟨T.thetaInner j hadj hrj,hj⟩
end

def plane (g : Sound G) := Nonempty (GraphMinor.HP25.PlaneEmbedding (simple g) univ)

/-- Work directly with the whole graph, using the root between two
of its neighbours on the society boundary. -/
theorem split (g : Sound G) (r : V) : plane g ∨ ∃ t : Theta (simple g), t.z = r := by
  classical
  by_cases a : ∃ t : Theta (simple g), t.z = r
  · exact Or.inr a
  left
  let s := N G r
  let L := [s 0,r,s 1]
  have k : L.Nodup := by
    have u : s 0 ≠ s 1 := (g.inj r).ne (by decide)
    have l : s 0 ≠ r := g.ne _ _
    have m : r ≠ s 1 := (g.ne _ _).symm
    simp [L,u,l,m]
  have h : L ≠ [] := by simp [L]
  have c : ∀ x ∈ L, x ∈ (univ : Set V) := fun _ _ => mem_univ _
  let S := society (simple g) univ L k h c
  have p : S.IsKConnected 3 := by
    apply society_isKConnected_three
    rintro T d D _ ⟨x,y⟩ b u t
    by_cases l : r ∈ T
    · have z : ∃ y ∈ L, y ∉ T := by
        by_contra! w
        have e : (L.toFinset : Set V) ⊆ T := fun _ y => w _ (List.mem_toFinset.mp y)
        have f := (ncard_le_ncard e).trans d
        rw [ncard_coe_finset,List.toFinset_card_of_nodup k] at f
        exact (by decide : ¬3 ≤ 2) f
      obtain ⟨z,j,l'⟩ := z
      exact u _ j (g.spread d (P := (· ∈ D)) (fun _ _ _ f m e =>
        (t _ e _ (mem_univ _) m).resolve_right f) _ (disjoint_left.mp b y) y _ l')
    exact u r (by simp [L]) (g.spread d (P := (· ∈ D)) (fun _ _ _ f m e =>
      (t _ e _ (mem_univ _) m).resolve_right f) _ (disjoint_left.mp b y) y _ l)
  have n : ∀ y, (simple g).Adj r y ↔ y = s 0 ∨ y = s 1 ∨ y = s 2 := by
    intro y
    constructor
    · rintro ⟨i,rfl⟩
      rcases slot_cases i with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr rfl)
    rintro (rfl|rfl|rfl) <;> exact adj _ _ _
  have t := GraphMinor.GM09.theorem_2_4_proof S p (society_not_cross rfl)
    (fun ⟨_,_,_,u⟩ => a (rooted_tripod k n (exists_tripod u).some))
  obtain ⟨φ⟩ := planeEmbedding_of_rural (show 3 ≤ [s 0,r,s 1].length from le_rfl) t
  exact ⟨planeEmbeddingMono φ (fun _ _ _ _ e => ⟨e,mem_univ _,mem_univ _⟩)⟩

#print axioms split

end Cubic

end
end SCG.GMT
