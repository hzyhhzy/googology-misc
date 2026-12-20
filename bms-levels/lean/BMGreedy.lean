import BMDescent
import BMNumeric

/-!
A total recognizer for the actual generated domain, not a test of a
conjectural normal-form condition. The intentionally simple variant
performs one turn at a time and retains the last generator.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k x y z t n r s : Nat} {P Q A B S G : Table h}

def roll (G : Table h) (n : Nat) := (G.expand n).take n

def gate (P S : Table h) := S.take (P.mismatch S)

structure Gate (P G : Table h) : Prop where
  live : G.Live
  std : G.Standard
  short : G.n ≤ P.n
  eq : P = G.roll P.n

theorem Live.roll_n (hl : G.Live) (n : Nat) : (G.roll n).n = n := by
  have hg := Nat.mul_le_mul_left n hl.wpos
  rw [Nat.mul_one] at hg
  rw [roll,take_n,hl.expand_n,Nat.min_eq_left (by omega)]

theorem Live.roll_diff (hl : G.Live) (hn : G.n ≤ n) :
    Diff (G.roll n) G G.n G.top := by
  have h0 := hl.npos
  exact (hl.term_diff (k := n) (by omega)).leftPre ((G.expand n).take_pre _)
    (by change G.n ≤ (G.roll n).n; rw [hl.roll_n]; exact hn)

theorem Live.roll_desc (hl : G.Live) (n : Nat) : Desc G (G.roll n) :=
  .cons (expand_step hl.npos _) (desc_take _ _)

theorem Gate.standard (hg : Gate P G) : P.Standard := by
  have hs := hg.std.desc (hg.live.roll_desc P.n)
  rw [←hg.eq] at hs
  exact hs

theorem Gate.diff (hg : Gate P G) : Diff P G G.n G.top := by
  have d := hg.live.roll_diff hg.short
  rw [← hg.eq] at d
  exact d

theorem Gate.desc (hg : Gate P G) : Desc G P := by
  have d := hg.live.roll_desc P.n
  rw [← hg.eq] at d
  exact d

theorem Gate.pre (hg : Gate P G) : Pre P (G.expand P.n) := by
  have a : Pre (G.roll P.n) (G.expand P.n) := (G.expand P.n).take_pre _
  rw [←hg.eq] at a
  exact a

theorem gate_n (l : P ≺ₗ S) (hn : S.n ≤ P.n) : (P.gate S).n = P.mismatch S := by
  rw [gate,take_n,Nat.min_eq_left (l.difference hn).right]

theorem gate_diff (l : P ≺ₗ S) (hn : S.n ≤ P.n) :
    Diff P (P.gate S) (P.gate S).n (P.mismatchRow S (P.mismatch S)) := by
  have d := l.difference hn
  have e := gate_n l hn
  rw [e]
  exact d.rightPre (S.take_pre _) (Nat.le_of_eq e.symm)

theorem gate_live (l : P ≺ₗ S) (hn : S.n ≤ P.n) : (P.gate S).Live := by
  have d := gate_diff l hn
  by_cases e : (P.gate S).top = 0
  · have h₁ := d.lt
    rw [top_zero (by rw [e]; exact d.rpos)] at h₁; omega
  exact Nat.pos_of_ne_zero e

theorem gate_pre (P S : Table h) : Pre (P.gate S) S := S.take_pre _

theorem roll_decline (l : P ≺ₗ S) (hn : S.n ≤ P.n) :
    (P.gate S).roll P.n ≺ₗ S :=
  ((gate_live l hn).roll_diff (Nat.le_trans (P.gate_pre S).le hn)).lex.pre_right (P.gate_pre S)

/-- The second component records the last generator used by the descent. -/
def scan (P S G : Table h) : Table h × Table h :=
  if _test : P ≺ₗ S ∧ S.n ≤ P.n then
    scan P ((P.gate S).roll P.n) (P.gate S)
  else (S,G)
termination_by S.score P.n
decreasing_by exact (roll_decline _test.1 _test.2).score _test.2

def run (P : Table h) := P.scan (diag h P.n) (diag h 0)

def standardB (P : Table h) : Bool := P.same P.run.1

structure Log (P S G : Table h) : Prop where
  size : S.n = P.n
  last : S = diag h P.n ∨ Gate S G
  upper : P.Standard → ¬S ≺ₗ P

theorem Log.standard (l : Log P S G) : S.Standard := by
  rcases l.last with rfl | hg
  · exact diag_standard _ _
  exact hg.standard

theorem Log.init (P : Table h) : Log P (diag h P.n) (diag h 0) :=
  ⟨rfl,.inl rfl,fun _ => lex_diag_max _ (Nat.le_refl _)⟩

variable [R : Rank h]

include R in
theorem Log.follow (u : Log P S G) (l : P ≺ₗ S) :
    Log P ((P.gate S).roll P.n) (P.gate S) := by
  have hn := Nat.le_of_eq u.size
  have live := gate_live l hn
  have std : (P.gate S).Standard := u.standard.take _
  have len := live.roll_n P.n
  refine ⟨len,.inr ⟨live,std,?_,?_⟩,?_⟩
  · rw [len]; exact Nat.le_trans (P.gate_pre _).le hn
  · rw [len]
  intro hp
  have lg := (gate_diff l hn).lex
  have d := std.desc_of_not_lt hp lg.asymm
  exact fun e => (d.term (Ne.symm lg.ne) (Nat.le_refl _))
    (((P.gate S).expand P.n).take_pre _ |>.lex_reflect (Nat.le_of_eq len.symm) e)

include R in
theorem Log.stop (u : Log P S G) :
    Log P (P.scan S G).1 (P.scan S G).2 ∧ ¬P ≺ₗ (P.scan S G).1 := by
  induction S,G using scan.induct P with
  | case1 S G e ih =>
    rw [scan, dif_pos e]
    exact ih (u.follow e.1)
  | case2 S G e =>
    rw [scan,dif_neg e]
    exact ⟨u,fun a => e ⟨a,Nat.le_of_eq u.size⟩⟩

include R in
theorem run_log (P : Table h) : Log P P.run.1 P.run.2 := (Log.init _).stop.1

include R in
theorem run_noLess (P : Table h) : ¬ P ≺ₗ P.run.1 := (Log.init _).stop.2

include R in
theorem standard_iff_run : P.Standard ↔ P = P.run.1 := by
  constructor
  · intro hs
    rcases lex_total P P.run.1 with x|x|x
    · exact False.elim (P.run_noLess x)
    · exact x
    exact False.elim (P.run_log.upper hs x)
  intro h
  have := P.run_log.standard
  rw [←h] at this
  exact this

include R in
@[simp] theorem standardB_iff : P.standardB = true ↔ P.Standard := by
  rw [standardB,same_iff,standard_iff_run]

instance : Decidable (Standard P) := decidable_of_iff _ standardB_iff

include R in
theorem Standard.last_gate (hp : P.Standard) (ne : P ≠ diag h P.n) : Gate P P.run.2 := by
  have hs := P.run_log.last
  rw [← standard_iff_run.mp hp] at hs
  exact hs.resolve_left ne

end BM.Table
