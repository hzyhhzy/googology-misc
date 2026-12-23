import FreeStreamRank
import FreeReturnNorm
import FreeVerified
/-! Finite witnesses for one step of a rank comparison.
The raw tables are arbitrary. Each constructor dispatches to a proved predicate. -/
namespace BM.Table.Free.Network
set_option autoImplicit false
variable {h : Nat} {P Q : Table (h+1)}

inductive Reason where
  | relabel (D : Plan) (L : List Edge)
  | reverseRelabel (D : Plan) (L : List Edge)
  | inject (D : Plan) (L : List Edge)
  | stream (D : Plan) (L : List Edge)
  | reduce (U V : Demotion.Pairs)
  | protect (I : List Nat) (F : Guard.Pairs.Evidence)
  | delayed (I : List Nat)
  | block (I D : List Nat)
  | ancestor (I : List Nat)
  | turnLeft
  | turnRight
  | term (k : Nat)
  | toCeiling
  | fromFloor

def atIndex (t : List Nat) (i : Nat) := t[i]?.getD 0

def valid (P Q : Table (h+1)) : Reason → Bool
  | .relabel d l => decide (pass l d P Q)
  | .reverseRelabel d l => decide (pass l d Q P)
  | .inject d l => decide (RowLE.pass l d P Q)
  | .stream d l => decide (RowLE.Stream.check P Q d l)
  | .reduce u v => decide (Demotion.test P Q u v)
  | .protect i e => decide (Guard.Pairs.accept P Q i e)
  | .delayed i => decide (P.Marked ∧ Deferred.accepts P Q (atIndex i))
  | .block i d => decide (Return.accept P Q (atIndex i) (atIndex d))
  | .ancestor i => decide ((P.Marked ∨ Q.Marked) ∧ path P Q i)
  | .turnLeft => decide (0 < Q.top ∧ P = Q.turn)
  | .turnRight => decide (0 < P.top ∧ P.turn = Q)
  | .term k => decide (0 < Q.n ∧ P = Q.expand k)
  | .toCeiling => decide (ceiling P = Q)
  | .fromFloor => decide (P = floor Q)

theorem valid.le {e : Reason} (ok : valid P Q e = true) : rho P ≤ rho Q := by
  cases e <;> simp only [valid,decide_eq_true_eq] at ok
  · exact (equal_iff_rho.mp ok.rank).le
  · exact (equal_iff_rho.mp ok.rank).symm.le
  · exact not_lt.mp ok.rank
  · exact not_lt.mp ok.rank
  · exact test_le ok
  · exact pairs_le ok
  · exact not_lt.mp ((Deferred.accepts_iff.mp ok.2).rank ok.1)
  · exact not_lt.mp ok.rank
  · rcases ok.1 with a|b
    · exact not_lt.mp (MarkedSource.rank ok.2.emb a)
    exact ok.2.rank_le b
  · obtain ⟨l,rfl⟩ := ok
    exact (equal_iff_rho.mp (Live.turn_eq (P:=Q) l)).le
  · obtain ⟨l,rfl⟩ := ok
    exact (equal_iff_rho.mp (Live.turn_eq (P:=P) l)).symm.le
  · obtain ⟨n,rfl⟩ := ok
    exact not_lt.mp (expand_below n _).weak
  · rw [←ok]
    exact not_lt.mp (ceiling_rank P)
  rw [ok]
  exact not_lt.mp (floor_rank Q)

end BM.Table.Free.Network
