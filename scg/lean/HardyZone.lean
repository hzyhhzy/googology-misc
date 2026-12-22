import HardyScale

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open Tower Relay Graph.Cylinder
variable {n k m : ℕ} {s d : Tower.State} {p : Fin 4} {z : Zone n}

theorem next_q (r : Tower.Step s p d k) : d.x.q ≤ s.x.q + 1 := by
  cases r with
  | enter => exact Nat.le_succ _
  | turn _ h => exact High.rise h

theorem peak_limit (s : Tower.State) : s.x.peak ≤ s.x.q + s.x.arg.count :=
  Nat.findGreatest_le _

theorem tower_rise (r : Tower.Step s p d k) :
    d.tier.inner ≤ s.tier.inner + (s.x.peak+3) := by
  cases r with
  | enter =>
    change s.tier.inner + s.x.peak + 3 ≤ _
    omega
  | @turn x b _ _ =>
    exact (Tier.cut_prefix s.tier x.q).le.trans (Nat.le_add_right ..)

theorem road_q (r : machine.Road z.init d) : d.x.q ≤ 2 + r.size := by
  induction r with
  | root => exact z.two.le
  | @step s v u ih =>
    exact (next_q u.step).trans (by rw [Unfolding.Road.size]; omega)

theorem init_rank (h : z.x.val.count ≤ m) : machine.rank z.init ≤ 2*m+1 := by
  change 2*z.x.val.count + (if z.init.sat then 0 else 1) ≤ _
  split <;> omega

theorem road_peak (r : machine.Road z.init d) (h : z.x.val.count ≤ m) :
    d.x.peak+3 ≤ 3*m+8 := by
  have u := r.limit.trans (init_rank h)
  have w := road_q r
  have v := peak_limit d
  change r.size + (2*d.x.val.count + (if d.sat then 0 else 1)) ≤ _ at u
  rw [High.val,F.count_node] at u
  omega

theorem road_cost (r : machine.Road z.init d) (h : z.x.val.count ≤ m) :
    d.tier.inner ≤ n+9+r.size*(3*m+8) := by
  induction r with
  | root =>
    change 3+(n+3)+3 ≤ n+9+0*(3*m+8)
    rw [Nat.zero_mul]; omega
  | @step s v u ih =>
    have g := (tower_rise u.step).trans (Nat.add_le_add ih (road_peak v h))
    rw [Unfolding.Road.size,Nat.succ_mul,← Nat.add_assoc]
    exact g

theorem budget_max (e : n ≤ m) (h : z.x.val.count ≤ m) (i : z.Point) :
    z.D.budget i ≤ extent m := by
  have g := road_cost i.2 h
  have u := Nat.mul_le_mul_right (3*m+8)
    ((Nat.le_add_right i.2.size _).trans (i.2.limit.trans (init_rank h)))
  change 64 + 2*i.1.tier.inner ≤ _
  unfold extent
  omega

theorem point_bound (h : z.x.val.count ≤ m) : Fintype.card z.Point ≤ 5^(2*m+1) := by
  apply unfold_bound (T := machine) (x := z.init) (k := 4) _ (init_rank h)
  intro i
  exact (Fintype.card_le_of_injective _ (Tower.Link.inj (s := i.1))).trans_eq
    (Fintype.card_fin _)

theorem loom_bound {I L : Type} [Fintype I] (A : Loom I L)
    (b : ∀ i, A.budget i ≤ k) : Fintype.card A.Pt ≤ Fintype.card I * area k :=
  sigma_le (X := fun i => (A.stamp i).Space)
    (fun i => (area_card (A.stamp i)).trans (area_rise (b i)))

theorem zone_bound (e : n ≤ m) (h : z.x.val.count ≤ m) : Fintype.card z.Pt ≤ pieces m :=
  (loom_bound z.D (budget_max e h)).trans (Nat.mul_le_mul_right _ (point_bound h))

theorem start_le (e : n ≤ m) : startBudget n ≤ extent m := by
  change 64 + 2*(3+(n+3)+3) ≤ _
  unfold extent
  omega

theorem piece_room (m) : pieces m ≤ Hardy.room m := by unfold Hardy.room; omega

theorem card_control (e : n ≤ m) (a : Tag) :
    Fintype.card ((palette n).Space a) ≤ pieces m := by
  have l : Fintype.card (Site (Scale.size (startBudget n))) ≤ area (startBudget n) := by
    rw [Stamp.base_card]; exact Nat.le_add_right ..
  exact ((size_control n a).le.trans (l.trans (area_rise (start_le e)))).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide : 0 < 5)))

theorem point_cost (e : n ≤ m) (v : Expr n) (h : v.val.count ≤ m) :
    Fintype.card (points n v) ≤ Hardy.room m := by
  apply le_trans _ (piece_room m)
  change Fintype.card (Combined.Space (palette n) (Zone.kit n) v.kind) ≤ _
  generalize t : v.kind = a
  cases a with
  | inl a => exact card_control e a
  | inr z =>
    obtain rfl := Expr.atom_kind t
    exact zone_bound (z := z) e h

#print axioms point_cost
#print axioms budget_max

end
end SCG.Hardy
