import HardyTransfer

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F Upper
open Buchholz (O val val_E candidate ψ)
variable {i : Idx} {x y z a t : F} {h d n p b c k : ℕ} {α β : O} {l : List Trees}

def Near (k : ℕ) (x : F) :=
  x.All fun i a => i.untopD 0 ≤ k ∧ (i = ⊤ → a ≤ leaf 3)

theorem near_small (u : AtMost ↑p x) (e : p ≤ k) : Near k x := by
  apply u.imp
  intro j a l
  obtain ⟨q,rfl,b⟩ := WithTop.le_coe_iff.mp l
  exact ⟨b.trans e,fun h => (WithTop.coe_ne_top h).elim⟩

theorem near_child (u : Physical (node i a t)) (v : Near k (node i a t)) (e : 3 ≤ k) :
    Near (k+1) a := by
  cases i using WithTop.recTopCoe with
  | top => exact near_small (u.args.under_of_le (v.1.2 rfl)).atMost (e.trans (Nat.le_succ _))
  | coe p =>
    have h := hi_top_all (hi_high ⊤ a) (u.args.high ⊤) u.box.cap
    have r : Near (k+1) (high ⊤ a) := by
      apply h.imp
      rintro j y ⟨rfl,l,_⟩
      exact ⟨Nat.zero_le _,fun _ => l⟩
    have s := near_small u.box.child (Nat.succ_le_succ (show p ≤ k from v.1.1))
    unfold Near at r s
    have q := all_cat.mpr ⟨r,s⟩
    rw [show high ⊤ a ++ a.kids = a from high_low ..] at q
    exact q

theorem near_indices (u : Physical x) (v : Near k x) (e : 3 ≤ k) : Indices (k+x.count) x := by
  induction x generalizing k with
  | nil => trivial
  | node i a t ia it =>
    rw [count_node]
    have q := ia u.args (near_child u v e) (by omega)
    have r := it u.rest v.2 e
    exact ⟨v.1.1.trans (Nat.le_add_right ..),q.mono (by omega),r.mono (by omega)⟩

theorem rooted_indices (r : Rooted x) : Indices (3+x.count) x :=
  near_indices r.1 (near_small r.2 (by decide)) le_rfl

namespace Indices

theorem hold (e : Indices k x) (p : ℕ) : Indices k (reserve p x) := by
  cases x with
  | nil => trivial
  | node i a t =>
    rw [reserve]
    split
    · exact e.2.1.high _
    trivial

theorem bigger (e : Indices k x) (f : Indices k y) : Indices k (max x y) := by
  rcases le_total x y with v|v
  · rwa [max_eq_right v]
  rwa [max_eq_left v]

theorem boost (e : Indices k x) (i : Idx) : Indices k (augment i x) := by
  cases i using WithTop.recTopCoe with
  | top => exact e
  | coe p =>
    have t := e.low ⊤
    exact cat.mpr ⟨(e.high ⊤).bigger (t.hold p),t⟩

theorem read (e : Indices k x) : Indices k (decode x) := by
  induction x with
  | nil => trivial
  | node i a t ia it => exact ⟨e.1,(ia e.2.1).boost _,it e.2.2⟩

end Indices

theorem reserve_count (p : ℕ) (x : F) : (reserve p x).count ≤ x.count := by
  cases x with
  | nil => exact le_rfl
  | node i a t =>
    rw [reserve,count_node]
    split
    · exact (high_count _ _).trans (by omega)
    exact Nat.zero_le _

theorem double (i : Idx) (x : F) : (augment i x).count ≤ 2*x.count := by
  cases i using WithTop.recTopCoe with
  | top => change x.count ≤ _; omega
  | coe p =>
    change (max x.hdTop (reserve p x.kids) ++ x.kids).count ≤ _
    have a := head_count x
    have b := low_count ⊤ x
    have c := reserve_count p x.kids
    change x.kids.count ≤ x.count at b
    rw [count_cat]
    rcases le_total x.hdTop (reserve p x.kids) with u|u
    · rw [max_eq_right u]; omega
    rw [max_eq_left u];omega

theorem decode_bound (x : F) : (decode x).count+1 ≤ 3^x.count := by
  induction x with
  | nil => simp
  | node i a t ia it =>
    let z := 3^a.count * 3^t.count
    have e : 0 < (3:ℕ) := by decide
    have a' : (decode a).count+1 ≤ z := ia.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos e))
    have t' : (decode t).count+1 ≤ z := it.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos e))
    have c : (arg i a).count ≤ 2*(decode a).count := double i _
    rw [decode_node,count_node,count_node,Nat.pow_succ,Nat.pow_add]
    change _ ≤ z*3
    omega

def readValue (x : Trees) := val (decode x.val)
def readBound (b : ℕ) := 3^b+3+b

theorem read_elem : Elementary readBound :=
  (((Elementary.const 3).pow Elementary.var).add (Elementary.const 3)).add Elementary.var

theorem read_name (x : Trees) (c : x.val.count ≤ b) : Named (readBound b) (readValue x) := by
  have q := (decode_bound x.val).trans (Nat.pow_le_pow_right (by decide) c)
  unfold readBound
  exact ⟨decode x.val,decode_ot x.property.1,rfl,by omega,
    (rooted_indices x.property).read.mono (by omega)⟩

#print axioms rooted_indices
#print axioms decode_bound
#print axioms read_name

end
end SCG.Hardy
