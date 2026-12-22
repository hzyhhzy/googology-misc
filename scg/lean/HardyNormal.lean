import HardyDecode

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Upper
open Buchholz (O val val_E candidate ψ val_strict val_cat val_one val_nil)
variable {i : Idx} {x y z a t : F} {h d n p b c k : ℕ} {α β : O} {l : List Trees} {P : ℕ → ℕ}

def stepArg (k : ℕ) := S ++ leaf (k+1)
def stop (k : ℕ) := one lo (stepArg k)

theorem step_arg_value (k : ℕ) : val (stepArg k) = budget (k+1) := by
  unfold stepArg S crown leaf
  rw [val_cat,val_one,val_one,val_one,val_nil,Buchholz.psi_zero,Buchholz.psi_zero]
  change Buchholz.psi ⊤ Buchholz.Ω₃ + _ = _
  rw [Buchholz.psi_top_Ω₃]
  rfl

theorem stop_value (k : ℕ) : val (stop k) = cutoff k := by
  rw [stop,val_one,step_arg_value]
  rfl

theorem stop_ot (k : ℕ) : OT (stop k) := by
  have n : OT (stepArg k) :=
    (ot_crown 3).cat_cut (ot_leaf _) (hi_crown 3) (all_one.mpr (WithTop.coe_lt_top _))
  refine norm_one.mpr ⟨(Buchholz.clear_iff n).mpr ?_,n⟩
  rw [step_arg_value]
  exact budget_visible

theorem step_arg_lt (u : Indices k a) (e : a < R) : a < stepArg k := by
  cases a with
  | nil => exact nil_lt_node
  | node i a t =>
    change node i a t < node ⊤ (leaf 3) (one ⊤ nil) at e
    change node i a t < node ⊤ (leaf 3) (leaf (k+1))
    rcases node_lt_iff.mp e with l|⟨rfl,l|⟨rfl,l⟩⟩
    · exact lt_idx l
    · exact lt_arg l
    apply node_lt_node_same.mpr
    cases t with
    | nil => exact nil_lt_node
    | node j b v =>
      have q : j < ⊤ := by
        rcases node_lt_iff.mp l with m|⟨_,m|⟨_,m⟩⟩
        · exact m
        · exact (not_lt_nil m).elim
        exact (not_lt_nil m).elim
      cases j using WithTop.recTopCoe with
      | top => exact (lt_irrefl _ q).elim
      | coe p => exact lt_idx (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le u.2.2.1))

theorem cut_le (u : Indices k x) (e : x < E) : x < stop k := by
  cases x with
  | nil => exact nil_lt_node
  | node i a t =>
    rcases node_lt_iff.mp e with l|⟨rfl,l|⟨_,l⟩⟩
    · exact lt_idx l
    · exact lt_arg (step_arg_lt u.2.1 l)
    exact (not_lt_nil l).elim

theorem read_first (p : ℕ) : readValue ⟨first p,first_rooted p⟩ < cutoff (3*p+15) := by
  rw [← stop_value]
  have w : Indices (3*p+15) (decode (first p)) :=
    ((rooted_indices (first_rooted p)).mono (by rw [first_count]; omega)).read
  exact val_strict (decode_ot (first_rooted p).1) (stop_ot _) (cut_le w (decode_lt_E (first_rooted _)))

theorem read_order {x y : Trees} (h : x.val < y.val) : readValue x < readValue y :=
  val_strict (decode_ot x.property.1) (decode_ot y.property.1)
    (decode_strict x.property.1 y.property.1 h)

theorem standard_fall (u : ∀ b, readBound b ≤ tower d b) (e : tower d b ≤ c)
    (x : Trees) (a : readValue x ≤ α) (r : Local h b x.val l) :
    Descent (h+d) c α (l.map readValue) := by
  induction l generalizing x b c α with
  | nil => trivial
  | cons y l ih =>
    obtain ⟨v,q,w⟩ := r
    exact ⟨(read_order v).trans_le a,(read_name y q).more ((u b).trans e),
      ih (tower_bind e h) y le_rfl w⟩

theorem LocalControl.standard (r : LocalControl P) :
    StandardControl (fun n => 3*P n+15) := by
  obtain ⟨d,u⟩ := read_elem
  obtain ⟨h,v⟩ := r
  refine ⟨h+d,fun n t e => ?_⟩
  obtain ⟨l,w,z⟩ := v n t e
  exact ⟨l.map readValue,standard_fall u (tower.compose d h n).le _ (read_first _).le w,
    by rw [List.length_map]; exact z⟩

theorem standard_iff : LocalPoly ↔ StandardPoly := by
  refine ⟨?_,StandardPoly.localPoly⟩
  rintro ⟨p,q,v⟩
  exact ⟨_,((Poly.const 3).mul q).add (Poly.const 15),v.standard⟩

theorem names_iff : BoundedPoly ↔ StandardPoly := local_iff.symm.trans standard_iff

theorem growth_names_iff [IsWellFounded _ (Next subcubic)] : PolyEq scg hardy ↔ StandardPoly :=
  growth_iff.trans standard_iff

#print axioms read_first
#print axioms names_iff
#print axioms growth_names_iff

end
end SCG.Hardy
