import FreeNetworkEdge

/-! A pair of finite paths between arbitrary tables. Evaluate the
canonical marked bounds only at the two extremities. -/
namespace BM.Table.Free.Network
set_option autoImplicit false
variable {h : Nat} {P Q A B C : Table (h+1)}

abbrev Route (h : Nat) := List (Table (h+1) × Reason)

def walk (back : Bool) (P : Table (h+1)) : Route h → Option (Table (h+1))
  | [] => some P
  | (Q,e)::rest =>
      if (if back then valid Q P e else valid P Q e) then walk back Q rest else none

variable {l r : Route h}

theorem walk.up (z : walk false P r = some Q) : rho P ≤ rho Q := by
  induction r generalizing P with
  | nil => simp only [walk,Option.some.injEq] at z; rw [z]
  | cons x rest ih =>
    obtain ⟨M,e⟩ := x
    simp only [walk,Bool.false_eq_true,if_false] at z
    split at z
    · rename_i ok
      exact (valid.le ok).trans (ih z)
    contradiction

theorem walk.down (z : walk true P l = some Q) : rho Q ≤ rho P := by
  induction l generalizing P with
  | nil => simp only [walk,Option.some.injEq] at z; rw [z]
  | cons x rest ih =>
    obtain ⟨M,e⟩ := x
    simp only [walk,if_true] at z
    split at z
    · rename_i ok
      exact (ih z).trans (valid.le ok)
    contradiction

def solve (P : Table (h+1)) (l r : Route h) : Option (Table (h+1)) :=
  match walk true P l, walk false P r with
  | some A, some C =>
    let X := Parents.normalize (floor A) (floor_marked A)
    let Y := Parents.normalize (ceiling C) (ceiling_marked C)
    if X = Y then some X else none
  | _, _ => none

theorem solve_correct (s : solve P l r = some B) :
    B.Standard ∧ rho B = rho P ∧
    (∀ S : Table (h+1), S.Standard → rho S = rho P → S = B) ∧
    ∃ A : Table (h+1), walk true P l = some A ∧ B.n ≤ 2^((A.n-1)*max 1 (h+1)) := by
  unfold solve at s
  cases lo : walk true P l with
  | none => rw [lo] at s; contradiction
  | some A =>
    cases hi : walk false P r with
    | none => rw [hi,lo] at s; contradiction
    | some C =>
      rw [lo,hi] at s
      dsimp only at s
      split at s
      · rename_i v
        cases s
        obtain ⟨a,x,_,_,w,u⟩ := Parents.normalize_correct (floor_marked A)
        have y := (Parents.normalize_correct (ceiling_marked C)).2.1
        have eq : rho (floor A) = rho (ceiling C) := x.symm.trans ((congrArg rho v).trans y)
        have p : rho (floor A) ≤ rho A := not_lt.mp (floor_rank A)
        have q : rho C ≤ rho (ceiling C) := not_lt.mp (ceiling_rank C)
        have z : rho (floor A) = rho P :=
          le_antisymm (p.trans (walk.down lo)) ((walk.up hi).trans (q.trans_eq eq.symm))
        exact ⟨a,x.trans z,fun S t k => u S t (k.trans z.symm),A,rfl,w⟩
      contradiction
end BM.Table.Free.Network

#print axioms BM.Table.Free.Network.valid.le
#print axioms BM.Table.Free.Network.solve_correct
