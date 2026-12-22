import HardyZone
import SCGRelayProof

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open Relay Graph.Cylinder
variable {n m k : ℕ} {v w : Expr n} {z : Zone n} {x : Base n}

theorem one_room (m : ℕ) : 1 ≤ Hardy.room m := by unfold Hardy.room; omega

theorem value_zero (x : Arg n) : (Expr.value x).fuel = 0 := by
  rcases Expr.cases_value x with ⟨_,h,_⟩|⟨_,h,_⟩ <;> rw [h] <;> rfl

theorem send_limit (h : z.x.val.count ≤ m) (i : z.Point) (p : Zone.Extra i) :
    (Zone.send i p).fuel ≤ Hardy.room m := by
  cases p with
  | inl w =>
    rw [Zone.send]
    split
    · exact one_room _
    exact Nat.zero_le _
  | inr b =>
    rw [Zone.send]
    split
    · split <;> exact Nat.zero_le _
    split
    · change i.1.x.peak+1 ≤ _
      have := road_peak i.2 h
      unfold Hardy.room
      omega
    exact one_room _

theorem plug_limit (e : n ≤ m) (h : z.x.val.count ≤ m) (p : z.Pt) :
    (z.plug p).fuel ≤ Hardy.room m := by
  rw [Zone.plug]
  split
  · exact send_limit h _ _
  let S := z.D.stamp p.1
  change (S.code p.2).val + (Stamp.digits (z.D.budget p.1) - (S.code p.2).val) + 1 ≤ _
  have w : (S.code p.2).val < Stamp.digits (z.D.budget p.1) := (S.code p.2).isLt
  have t := digits_upper (budget_max e h p.1)
  unfold Hardy.room
  omega

def Idle (m : ℕ) (v : Expr n) : Prop :=
  v.val.count ≤ m ∧ v.fuel ≤ Hardy.room m

theorem lex_first {x y : ℕ × ℕ} (u : Prod.Lex (· < ·) (· < ·) x y) : x.1 ≤ y.1 := by
  cases u with
  | left _ _ h => exact h.le
  | right => exact le_rfl

theorem lex_encode {x y : ℕ × ℕ} (u : Prod.Lex (· < ·) (· < ·) x y) (p : x.2 ≤ k) :
    x.1*(k+1) + x.2 < y.1*(k+1) + y.2 := by
  cases u with
  | @left a b c d h =>
    have v := Nat.mul_le_mul_right (k+1) h
    rw [Nat.succ_mul] at v
    simp only at p ⊢
    omega
  | right _ h => exact Nat.add_lt_add_left h _

theorem idle_next (e : n ≤ m) (s : Idle m v) (a : Edge v k w) : Idle m w := by
  refine ⟨?_,?_⟩
  · exact (lex_first a.small).trans s.1
  cases a with
  | head => exact one_room _
  | left | value => rw [value_zero]; exact Nat.zero_le _
  | right | row | tail => exact Nat.zero_le _
  | plug z => exact plug_limit e s.1 _
  | first r | second r =>
    obtain ⟨_,l⟩ := s
    simp [Expr.fuel] at l ⊢
    omega
  | height k | tick _ k => exact (Nat.le_succ _).trans s.2

theorem idle_at (e : n ≤ m) (s : Idle m v) (p : (rules n).Path v w) : Idle m w := by
  induction p with
  | refl => exact s
  | cons a _ ih => exact ih (idle_next e s a)

def weight (m : ℕ) (v : Expr n) := v.val.count*(Hardy.room m+1) + v.fuel

def volume (m : ℕ) := (Hardy.room m+1)^(m*(Hardy.room m+1)+1)

theorem volume_elem : Elementary volume :=
  let a := room_elem.add (Elementary.const 1)
  a.pow ((Elementary.var.mul a).add (Elementary.const 1))

theorem body_limited (e : n ≤ m) (p : x.val.count ≤ m) :
    Limited (kit n) (weight m) (Hardy.room m) (bodyTree x) := by
  have g : Idle m (.root x) := ⟨p,Nat.zero_le _⟩
  have ok (i : (bodyTree x).Pos) : Idle m ((bodyTree x).label i) :=
    idle_at e g ((rules n).at_tree (.root x) i)
  refine ⟨fun i => point_cost e _ (ok i).1,?_⟩
  intro i k j h
  have a : Edge ((bodyTree x).label i) k ((bodyTree x).label j) :=
    ((rules n).chart (.root x)).follows i k j h
  exact lex_encode a.small (ok j).2

theorem body_count (e : n ≤ m) (p : x.val.count ≤ m) :
    Fintype.card (bodyTree x).Pos ≤ volume m := by
  apply pattern_bound (r := m*(Hardy.room m+1)) ((grammar n).good x) (body_limited e p)
  change weight m ((rules n).tree (.root x)).head ≤ _
  rw [((rules n).chart (.root x)).head]
  exact Nat.mul_le_mul_right _ p

#print axioms body_count
#print axioms volume_elem

end
end SCG.Hardy
