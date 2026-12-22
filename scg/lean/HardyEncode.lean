import HardyIndex
import HardyElementary

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F
variable {i : Idx} {x a t : F} {p k d u v w : ℕ}

def tokenBound (d u : ℕ) := (d+1)*(2*u+3)

theorem token_base (d u : ℕ) : 2*u+3 ≤ tokenBound d u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem token_next (c : p+1 ≤ k) (r : v ≤ tokenBound (k-(p+1)) w) (h : w ≤ u) :
    v+(2*u+3) ≤ tokenBound (k-p) u := by
  unfold tokenBound at *
  rw [show k-p = k-(p+1)+1 by omega,Nat.succ_mul (k-(p+1)+1) (2*u+3)]
  exact Nat.add_le_add_right (r.trans (Nat.mul_le_mul_left _ (show 2*w+3 ≤ 2*u+3 by omega))) _

theorem token_more (e : d ≤ k) : tokenBound d u ≤ tokenBound k u :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ e)

theorem token_merge {n m : ℕ} (z : w+(2*u+3) ≤ v) (a : n ≤ u) (b : m ≤ u) :
    n+(w+m+1) ≤ v := by omega

theorem arg_label {p : ℕ} {a : F} (r : Ready ↑p a) (e : a.maxRoot ≤ k) :
    (writeArg ↑p a).count ≤ tokenBound (k-p) (encode a).count := by
  rw [writeArg_eq r]
  change (encode (front p a ++ body p a)).count ≤ _
  rw [encode_cat,count_cat]
  rcases lt_or_ge a.hdTop (crown (p+1)) with g|g
  · rw [front_of_lt g,body_of_lt g,hdTop,encode_high]
    have h := high_count ⊤ (encode a)
    have l := low_count (cut p) (encode a)
    rcases regular_cases p a with b|⟨s,_,b⟩
    · rw [b,tailAt,encode_low]
      exact le_trans (by omega) (token_base ..)
    have c : p+1 ≤ k := (lt_of_not_ge fun q => s.ne (pivot_eq_head q).symm).le.trans e
    have t : (encode (pivot p a)).count ≤ (encode a).count := by
      rw [pivot,encode_high]
      exact high_count ..
    have v := token_next c (arg_label r.pivot ((maxRoot_pivot p a).trans e)) t
    rw [b,encode_node,count_node,tailAt,encode_low]
    exact token_merge v h l
  have c : p+1 ≤ k :=
    (show p+1 ≤ 3 from le_of_not_gt fun t => (crown_strict t).not_ge (g.trans r.cap)).trans
      ((maxRoot_ge _).trans e)
  rw [front_of_le g,body_of_le g,encode_crown]
  change 2+((writeArg ↑(p+1) a).count+0+1) ≤ _
  have v := token_next c (arg_label r.next e) le_rfl
  refine le_trans ?_ v
  omega
termination_by k-p
decreasing_by all_goals omega

theorem arg_upper (r : Ready i a) (u : Indices k a) (l : 3 ≤ k) :
    (writeArg i a).count ≤ tokenBound k (encode a).count := by
  cases i using WithTop.recTopCoe with
  | top =>
    rw [writeArg_eq r,layer_top]
    exact (show (encode a).count ≤ 2*(encode a).count+3 by omega).trans (token_base ..)
  | coe p => exact (arg_label r (u.bound l)).trans (token_more (Nat.sub_le ..))

def radix (k : ℕ) := 3*(k+1)+2

theorem encode_cost (c : w ≤ tokenBound k u) :
    w+v+1+1 ≤ (u+1)*(v+1)*radix k := by
  let z := (u+1)*(v+1)
  have a : u+1 ≤ z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b : v+1 ≤ z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have p : w ≤ z * (3*(k+1)) := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ (k+1)]
    exact c.trans (Nat.mul_le_mul_left _ (by omega))
  unfold radix
  rw [Nat.mul_add]
  change w+v+1+1 ≤ z*(3*(k+1))+z*2
  omega

theorem encode_bound (r : Shelf x) (u : Indices k x) (l : 3 ≤ k) :
    (encode x).count+1 ≤ radix k ^ x.count := by
  induction x with
  | nil => simp
  | node i a t ia it =>
    have ar := r.all.1
    have c := arg_upper ar u.2.1 l
    have e := ia ar.shelf u.2.1
    have q := it ⟨r.ot.rest,r.all.2⟩ u.2.2
    rw [encode_node,count_node,count_node,Nat.pow_succ,Nat.pow_add]
    exact (encode_cost c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul e q))

def quota (k : ℕ) := radix k ^ k

theorem quota_elem : Elementary quota :=
  let r := ((Elementary.const 3).mul (Elementary.var.add (Elementary.const 1))).add
    (Elementary.const 2)
  r.pow Elementary.var

theorem encode_quota (r : Shelf x) (u : Indices k x) (l : 3 ≤ k) (s : x.count ≤ k) :
    (encode x).count ≤ quota k := (Nat.le_succ _).trans ((encode_bound r u l).trans
      (Nat.pow_le_pow_right (show 0 < radix k by unfold radix;omega) s))

#print axioms encode_bound
#print axioms encode_quota

end
end SCG.Hardy
