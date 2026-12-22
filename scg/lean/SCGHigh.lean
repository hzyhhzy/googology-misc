import SCGTierGap

namespace SCG.Tower
noncomputable section
open F
open scoped Classical
structure High where
  q : ℕ
  arg : F
  rest : F
  high : 2 ≤ q
  ok : Physical (node ↑q arg rest)

variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {i j : Idx} {l : F}
namespace High

def val (x : High) := node ↑x.q x.arg x.rest
def colour (x : High) := x.arg.hdTop
def peak (x : High) := F.peak x.q x.arg
def arm (x : High) (b : Bool) := if b then x.rest else x.arg.kids

theorem normal (x : High) : Physical x.val := x.ok

theorem inj : Function.Injective val := by
  rintro ⟨i,a,t,h,m⟩ ⟨j,b,u,w,n⟩ eq
  obtain ⟨d,rfl,rfl⟩ := node.inj eq
  obtain rfl : i = j := WithTop.coe_eq_coe.mp d
  rfl

theorem cap (x : High) : x.colour ≤ S := x.ok.box.cap
theorem peak_le (x : High) : x.q ≤ x.peak := F.peak_ge _ _

theorem below (x : High) (b : Bool) : (x.arm b).count < x.val.count := by
  have h : x.arg.kids.count ≤ x.arg.count := low_count _ _
  unfold arm val
  split <;> rw [count_node] <;> omega

theorem physical (x : High) (b : Bool) : Physical (x.arm b) := by
  cases b
  · exact x.ok.args.low _
  exact x.ok.rest

theorem upper (x : High) (b : Bool) : AtMost ↑(x.q+1) (x.arm b) := by
  cases b
  · exact x.ok.box.child
  exact x.ok.under.atMost.mono (WithTop.coe_le_coe.mpr (Nat.le_succ _))

theorem rise (h : x.arm b = y.val) : y.q ≤ x.q + 1 := by
  have u := x.upper b
  rw [h] at u
  exact WithTop.coe_le_coe.mp u.1

theorem arm_walk (x : High) (b : Bool) (m : i ≤ ↑x.q)
    (h : Walk i (x.arm b) j a) : Walk i x.val j a := by
  cases b
  · exact .down m (Walk.full' (k := ⊤) h)
  exact .next h

theorem full_seen {u v : F} (h : Seen i v l) : Seen i (u ++ v) l := by
  induction u with
  | nil => exact h
  | node _ _ _ _ e => exact .next e

theorem arm_seen (x : High) (b : Bool) (m : i ≤ ↑x.q)
    (h : Seen i (x.arm b) l) : Seen i x.val l := by
  cases b
  · refine .down m ?_
    have g := full_seen (u := F.high ⊤ x.arg) (v := low ⊤ x.arg) h
    rwa [high_low] at g
  exact .next h

theorem root_seen (m : p ≤ x.q) : Seen ↑p x.val x.val :=
  .root (WithTop.coe_le_coe.mpr m)

theorem le_of_seen (u : Seen ↑x.q y.val x.val) : x.val ≤ y.val :=
  u.le y.normal

theorem le_of_arms (e : x.q = y.q) (c : x.colour = y.colour)
    (g : ∀ b, x.arm b ≤ y.arm b) : x.val ≤ y.val := by
  unfold val
  rw [e]
  exact node_le_node.mpr (((head_kids c).mpr (g false)).lt_or_eq.imp_right
    (fun k => ⟨k,g true⟩))

theorem decide_head (e : x.q = y.q) (h : x.colour ≤ y.colour)
    (z : x.colour = y.colour → x.peak ≤ y.peak)
    (f : x.colour = y.colour → x.peak = y.peak → x.val ≤ y.val) :
    x.val ≤ y.val := by
  rcases h.lt_or_eq with u|u
  · unfold val
    rw [e]
    exact (lt_arg (lt_of_high_lt (i := ⊤) u)).le
  rcases (z u).lt_or_eq with l|l
  · unfold val
    rw [← e]
    change F.peak x.q _ < F.peak y.q _ at l
    rw [← e] at l
    exact (lt_arg (lt_of_peak_lt x.ok.box x.ok.args x.high u l)).le
  exact f u l

#print axioms decide_head
end High

end
end SCG.Tower
