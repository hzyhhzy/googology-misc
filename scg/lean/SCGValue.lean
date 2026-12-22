import SCGPsiTop

/-! Denotation on the whole class OT. Standard terms are already in
weakly decreasing order, so their ordinary sum equals the natural sum. -/
namespace SCG.Buchholz
open F Ordinal Order
open scoped Ordinal Cardinal

noncomputable section
variable {i j : Idx} {a b t u x y : F} {α β : O}

def val : F → O
  | nil => 0
  | node i a t => psi i (val a) + val t

@[simp] theorem val_nil : val nil = 0 := rfl
theorem val_node : val (node i a t) = psi i (val a) + val t := rfl
@[simp] theorem val_one : val (one i a) = psi i (val a) := by rw [val_node,val_nil,add_zero]
@[simp] theorem val_cat : val (x ++ y) = val x + val y := by
  induction x with
  | nil => simp
  | node i a t _ ih => rw [node_cat,val_node,val_node,ih,add_assoc]

theorem val_pos (i : Idx) (a t : F) : 0 < val (node i a t) :=
  (psi_pos _ _).trans_le le_self_add

theorem val_E : val E = candidate := by
  unfold E R S crown leaf candidate
  rw [val_one,val_cat,val_one,val_one,val_one,val_nil,psi_zero,psi_zero]
  change psi ↑(0 : ℕ) (psi ⊤ Ω₃ + Λ) = _
  rw [psi_top_Ω₃,mul_add,mul_one]

def Secured : F → Prop
  | nil => True
  | node i a t => C (val a) i (val a) ∧ Secured a ∧ Secured t

theorem Secured.build (s : Secured x) (l : ∀ ⦃z⦄, Hit i x z → val z < α) : C α i (val x) := by
  induction x with
  | nil => exact .base (Ω_pos i)
  | node j a t ia it =>
    apply C.add _ (it s.2.2 (fun _ g => l (.next g)))
    rcases lt_or_ge j i with m|m
    · exact .base (psi_lt_Ω m _)
    exact .collapse (l (.root m)) (ia s.2.1 (fun _ g => l (.down m g))) s.1

theorem under_lt (h : Under (one i a) t) (g : one i a < one j b) : t < one j b := by
  cases t with
  | nil => exact nil_lt_node
  | node k c u =>
    rcases node_lt_iff.mp (h.1.trans_lt g) with l|⟨rfl,l|⟨_,l⟩⟩
    · exact lt_idx l
    · exact lt_arg l
    exact (not_lt_nil l).elim

theorem coherent {x : F} (nx : OT x) :
    Secured x ∧ ∀ ⦃y⦄, OT y → x < y → val x < val y := by
  cases x with
  | nil =>
    refine ⟨trivial,?_⟩
    intro y _ l
    cases y with
    | nil => exact (not_lt_nil l).elim
    | node => exact val_pos _ _ _
  | node i a t =>
    obtain ⟨sa,ia⟩ := coherent nx.args
    obtain ⟨st,it⟩ := coherent nx.rest
    have g : C (val a) i (val a) := by
      apply sa.build
      intro z v
      exact (coherent (v.norm nx.args)).2 nx.args (nx.hd v)
    refine ⟨⟨g,sa,st⟩,?_⟩
    intro y ny l
    cases y with
    | nil => exact (not_lt_nil l).elim
    | node j b u =>
      have main (e : one i a < one j b) (r : psi i (val a) < psi j (val b)) :
          val (node i a t) < val (node j b u) := by
        have h : val t < psi j (val b) :=
          (it ny.first (under_lt nx.under e)).trans_eq val_one
        exact (psi_principal j _ r h).trans_le le_self_add
      rcases node_lt_iff.mp l with d|⟨rfl,d|⟨rfl,d⟩⟩
      · exact main (lt_idx d) (psi_level d _ _)
      · exact main (lt_arg d) (psi_strict g (ia ny.args d))
      exact add_lt_add_right (it ny.rest d) _
termination_by x.count
decreasing_by
  all_goals subst x
  all_goals simp only [count_node]
  all_goals first | omega | have := v.count_lt; omega

theorem val_strict (nx : OT x) (ny : OT y) (l : x < y) : val x < val y :=
  (coherent nx).2 ny l

theorem val_mono (nx : OT x) (ny : OT y) (l : x ≤ y) : val x ≤ val y := by
  rcases l.lt_or_eq with g|rfl
  · exact (val_strict nx ny g).le
  exact le_rfl

theorem val_lt_iff (nx : OT x) (ny : OT y) : val x < val y ↔ x < y :=
  ⟨fun g => lt_of_not_ge (fun e => g.not_ge (val_mono ny nx e)),val_strict nx ny⟩

theorem val_le_iff (nx : OT x) (ny : OT y) : val x ≤ val y ↔ x ≤ y :=
  ⟨fun g => le_of_not_gt (fun e => g.not_gt (val_strict ny nx e)),val_mono nx ny⟩

theorem val_principal (i : Idx) (a : F) : Principal (val (one i a)) := by
  rw [val_one]
  exact psi_principal _ _

theorem secure_head (n : OT (node i a t)) : C (val a) i (val a) :=
  (coherent n).1.1

theorem scale_gt (l : 0 < α) : α < α * ω := by
  have g := (isNormal_mul_right l).strictMono one_lt_omega0
  simpa only [mul_one] using g

theorem scale_principal (α : O) : Principal (α * ω) :=
  isPrincipal_add_mul_of_isPrincipal_add α one_lt_omega0.ne' isPrincipal_add_omega0

theorem under_scale (n : OT x) (g : OT (one i a)) (h : Under (one i a) x) :
    val x < val (one i a) * ω := by
  have v := scale_gt (val_pos i a nil)
  induction x with
  | nil => exact (val_pos i a nil).trans v
  | node j b t _ ih =>
    have l := (val_mono n.first g h.1).trans_lt v
    rw [val_one (i := j)] at l
    exact scale_principal _ l (ih n.rest h.2)

theorem val_tail_lt (n : OT (node i a t)) : val t < val (node i a t) := by
  have u := under_scale n.rest n.first n.under
  rw [val_one] at u
  exact lt_of_le_of_ne le_add_self (fun e => u.not_ge (add_eq_right_iff_mul_omega0_le.mp e.symm))

#print axioms val_E
#print axioms val_strict
end
end SCG.Buchholz
