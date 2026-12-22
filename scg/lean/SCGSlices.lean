import SCGCeiling
import SCGEndpointValue
import SCGNext

/-!
A graph construction need only reflect order on each slice separately.
The coding can depend on n. Slices are initial segments, which matters
because mere coverage of the trees would not suffice for cofinality.
-/
namespace SCG
open F IsWellFounded WellFounded Ordinal
noncomputable section

abbrev Slice (n : ℕ) := {x : Trees // Ceiling (n+3) x.val}
abbrev treeLT := ((· < ·) : Trees → Trees → Prop)
abbrev sliceLT (n : ℕ) := ((· < ·) : Slice n → Slice n → Prop)

def uncap (n : ℕ) : sliceLT n ↪r treeLT :=
  RelEmbedding.ofMonotone Subtype.val (fun _ _ l => l)

instance sliceWellOrder (n : ℕ) : IsWellOrder (Slice n) (· < ·) :=
  (uncap n).isWellOrder

def sliceOrdinal (n : ℕ) : Ordinal.{0} := type (sliceLT n)

theorem to_slice (n : ℕ) (x : Slice n) :
    typein treeLT x.val ≤ sliceOrdinal n := by
  let r := Subrel treeLT (treeLT · x.val)
  let f : {y // treeLT y x.val} → Slice n := fun y =>
    ⟨y.val,ceiling_down x.val.property y.val.property y.property x.property⟩
  have e : r ↪r sliceLT n := RelEmbedding.ofMonotone f (fun _ _ l => l)
  exact e.ordinal_type_le

theorem slices_exhaust : (⨆ n, sliceOrdinal n) = treeOrdinal := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (uncap n).ordinal_type_le
  by_contra! lt
  obtain ⟨x,hx⟩ := typein_surj treeLT lt
  obtain ⟨n,hn⟩ := above_any x.property
  let y : Slice n := ⟨⟨first n, first_rooted n⟩,ceiling_first n⟩
  have h : typein treeLT x < typein treeLT y.val := (typein_lt_typein _).mpr hn
  rw [hx] at h
  exact h.not_ge ((to_slice n y).trans (Ordinal.le_iSup sliceOrdinal n))

theorem slices_psi : (⨆ n, sliceOrdinal n) = Buchholz.candidate :=
  slices_exhaust.trans tree_eq_psi

/-- A classical order-reflection lower bound, independent of graph theory. -/
theorem linear_lower {A X : Type} {r : X → X → Prop} [IsWellFounded _ (Next r)]
    (s : A → A → Prop) [IsWellOrder _ s]
    (f : A → X) (reflect : ∀ x y, r (f x) (f y) → ¬s y x) :
    type s ≤ mot r := by
  have below (x : A) (t : List X) (avoid : ∀ y, s y x → ∀ z ∈ t, ¬r z (f y)) :
      rank s x ≤ rank (Next r) t := by
    induction x using (inferInstance : IsWellOrder _ s).wf.induction generalizing t with
    | h x ih =>
      rw [rank_eq s x]
      apply Ordinal.iSup_le
      rintro ⟨y,hy⟩
      apply Order.succ_le_iff.mpr
      have st : Next r (f y :: t) t := ⟨f y,rfl,avoid y hy⟩
      refine lt_of_le_of_lt (ih y hy _ ?_) (rank_lt_of_rel st)
      intro w hw z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact fun h => reflect y w h hw
      · exact avoid w (_root_.trans hw hy) z mem
  by_contra! l
  obtain ⟨x,hx⟩ := typein_surj s l
  have st : Next r [f x] [] := ⟨_,rfl,by simp⟩
  have k := below x [f x] (by
    intro y hy z hz
    obtain rfl := List.mem_singleton.mp hz
    exact fun h => reflect x y h hy)
  rw [rank_eq_typein,hx] at k
  exact (rank_lt_of_rel st).not_ge k

def SliceRealization {X : Type} (r : X → X → Prop) : Prop :=
  ∀ n, ∃ f : Slice n → X, ∀ x y, r (f x) (f y) → x.val.val ≤ y.val.val

theorem SliceRealization.lower {X : Type} {r : X → X → Prop} [IsWellFounded _ (Next r)]
    (h : SliceRealization r) : bmsOrdinal ≤ mot r := by
  rw [← tree_eq_bms,← slices_exhaust]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨f,hf⟩ := h n
  exact linear_lower (sliceLT n) f (fun x y e => (hf x y e).not_gt)

#print axioms slices_psi
#print axioms SliceRealization.lower
end
end SCG
