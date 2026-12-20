import BMConvert
/-!
The random-access rising chain formula. Heights and multiplicities are
kept together. A spine ends at a positive final count. Both the input
and the result are specified by address functions indexed from one.
-/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}


structure Tail where
  len : Nat
  get : Nat → Nat
  zero : ∀ {i}, i = 0 ∨ len < i → get i = 0

namespace Tail

def empty : Tail := ⟨0,fun _ => 0,fun _ => rfl⟩

def push (T : Tail) (a b : Nat) : Tail where
  len := b + T.len
  get i := if i = 0 then 0 else if i ≤ b then a else T.get (i-b)
  zero := by
    intro i e
    split
    · rfl
    rw [if_neg (by omega : ¬ i ≤ b)]
    exact T.zero (by omega)

def run (a b : Nat) := empty.push a b

@[simp] theorem len_push (T : Tail) (a b : Nat) : (T.push a b).len = b+T.len := rfl
@[simp] theorem len_run (a b : Nat) : (run a b).len = b := rfl

theorem front (T : Tail) (ha : 0 < i) (hi : i ≤ b) : (T.push a b).get i = a := by
  simp [push,Nat.ne_of_gt ha,hi]

theorem back (T : Tail) (hi : b < i) : (T.push a b).get i = T.get (i-b) := by
  simp [push,show i ≠ 0 by omega,Nat.not_le_of_gt hi]

theorem run_get (a b : Nat) (hi : 0 < i) :
    (run a b).get i = if i ≤ b then a else 0 := by
  simp [run,push,empty,Nat.ne_of_gt hi]

end Tail

def branch (s p b : Nat) := (s = 0 ∧ 0 < b) ∨ (2 ≤ s ∧ 0 < p)

instance : Decidable (branch s p b) := by unfold branch;infer_instance

def leftCount (s b : Nat) := if s = 0 then b else b+1

inductive Spine where
| tip (d b : Nat)
| more (d b : Nat) (rest : Spine)
deriving Repr

namespace Spine

def depth : Spine → Nat
| .tip d _ | .more d _ _ => d

def mass : Spine → Nat
| .tip _ b => b
| .more _ b S => S.mass+b

/-- Number of columns after the current anchor in the input. -/
def span : Spine → Nat
| .tip .. => 2
| .more _ _ S => S.span+1

def Legal (h : Nat) : Spine → Prop
| .tip d b => 0 < d ∧ d ≤ h ∧ 0 < b
| .more d _ S => 0 < d ∧ d < S.depth ∧ S.Legal h

def forks : Spine → Nat → Nat → Nat
| .tip .., _, _ => 0
| .more _ b S, s, p => S.forks (s+b) b + if branch s p b then 1 else 0

/-- Number of output columns, including the current anchor. -/
def width (S : Spine) (s p : Nat) := 3 * 2 ^ (S.forks s p)

def leaf : Spine → Nat → Tail → Tail
| .tip _ b, a, T => T.push (a+1) b
| .more _ b S, a, T => S.leaf (a+1) (T.push (a+1) b)

def raw : Spine → Nat → Tail → Nat → Nat → Nat
| .tip d b, a, T, i, r =>
  if i = 1 then (if r ≤ d then a else 0) else (T.push (a+1) b).get r
| .more d b S, a, T, i, r =>
  if i = 1 then (if r ≤ d then a else 0) else S.raw (a+1) (T.push (a+1) b) (i-1) r

/-- i is relative: the anchor is at 0, the first child at 1. Returned
addresses are absolute. Exactly one recursive call is followed. -/
def col : Spine → Nat → Nat → Nat → Tail → Nat → Nat → Nat
| .tip d b, _, _, a, T, i, r =>
  if i = 1 then (if r ≤ d then a else 0) else (T.push (a+1) b).get r
| .more d b S, s, p, a, T, i, r =>
  if branch s p b then
    let w := S.width (s+b) b
    if i < w then S.col (s+b) b a (.run a (leftCount s b)) i r
    else if i = w then (if r ≤ d then a else 0)
    else S.col (s+b) b (a+w) (T.push (a+w) b) (i-w) r
  else S.col (s+b) b a (T.push a b) i r

variable {S : Spine}

theorem Legal.depth_pos (l : S.Legal h) : 0 < S.depth := by
  cases S <;> simp only [Legal,depth] at * <;> exact l.1

theorem Legal.depth_le (l : S.Legal h) : S.depth ≤ h := by
  induction S with
  | tip => exact l.2.1
  | more _ _ _ ih => exact Nat.le_trans (Nat.le_of_lt l.2.1) (ih l.2.2)

theorem Legal.mass_pos (l : S.Legal h) : 0 < S.mass := by
  induction S with
  | tip => exact l.2.2
  | more _ _ _ ih => have := ih l.2.2;rw [mass];omega

theorem span_le (S : Spine) : 2 ≤ S.span := by
  induction S <;> rw [span] <;> omega

theorem wide (S : Spine) (s p : Nat) : 3 ≤ S.width s p := by
  have r : 0 < 2^S.forks s p := Nat.pow_pos (by omega)
  unfold width;omega

@[simp] theorem tip_width (d b s p : Nat) : (tip d b).width s p = 3 := rfl

theorem one (e : ¬branch s p b) (S : Spine) :
    (more d b S).width s p = S.width (s+b) b := by simp [width,forks,e]

theorem two (e : branch s p b) (S : Spine) :
    (more d b S).width s p = S.width (s+b) b * 2 := by
  simp [width,forks,e,Nat.pow_succ,Nat.mul_assoc]

end Spine
end BM.Table.Rise
