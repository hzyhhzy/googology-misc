import HardySocketKey
import HardyCores

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

open Graph Upper.CutNode
namespace SocketCode
variable {p n r : ℕ} {x y : CutNode p}


set_option synthInstance.maxSize 4096

def tableLimit (m : ℕ) := (2^((m+1)*3))^((m+1)*3)
def nodeLimit (m : ℕ) := (m+1)*(tableLimit m*(4*4^m))
def coreLimit (m : ℕ) := (m+1)*(tableLimit m*(nodeLimit m)^m)

theorem table_count (h : r ≤ n) : Fintype.card (Tables r) ≤ tableLimit n := by
  simp only [Tables,Socket,Slot,Fintype.card_fun,Fintype.card_prop,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin,tableLimit]
  have d : (r+1)*3 ≤ (n+1)*3 := by omega
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) d) _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0<2)) d)

theorem node_count (n : ℕ) : Fintype.card (Domain n) ≤ nodeLimit n := by
  unfold Domain nodeLimit
  conv_rhs => lhs; rw [← Fintype.card_fin (n+1)]
  refine sigma_le (X := fun r : Fin (n+1) => Rows r.val) ?_
  intro r
  change Fintype.card (Tables r.val × Fin 4 × (Fin r.val → Fin 4)) ≤ _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := Fin r.val),Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul (table_count (Nat.le_of_lt_succ r.isLt))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ r.isLt)))

theorem bundle_count (n : ℕ) : Fintype.card (Bundle n) ≤ coreLimit n := by
  unfold Bundle coreLimit
  conv_rhs => lhs; rw [← Fintype.card_fin (n+1)]
  refine sigma_le (X := fun r : Fin (n+1) => Tables r.val × (Fin r.val → Domain n)) ?_
  intro r
  have h := Nat.le_of_lt_succ r.isLt
  rw [Fintype.card_prod,Fintype.card_fun (α := Fin r.val),Fintype.card_fin]
  refine Nat.mul_le_mul (table_count h) ((Nat.pow_le_pow_left (node_count n) _).trans
    (Nat.pow_le_pow_right ?_ h))
  unfold nodeLimit tableLimit
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos
    (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))

theorem node_bad (p : ℕ) : BallBound (CutNode.rel (p := p)) CutNode.size nodeLimit :=
  fun _ _ h r => (card_bad h r key key_rel).trans (node_count _)

theorem core_bad (p : ℕ) : BallBound (LargeCore.relates (p := p))
    (fun x => x.parent.size) coreLimit :=
  fun _ _ h r => (card_bad h r bundleKey bundleKey_rel).trans (bundle_count _)

open Elementary in
theorem elementary : Elementary coreLimit := by
  have d := (var.add (const 1)).mul (const 3)
  have t : Elementary tableLimit := ((const 2).pow d).pow d
  have u : Elementary nodeLimit :=
    (var.add (const 1)).mul (t.mul ((const 4).mul ((const 4).pow var)))
  exact (var.add (const 1)).mul (t.mul (u.pow var))

end SocketCode

#print axioms SocketCode.core_bad
#print axioms SocketCode.elementary

end
end SCG.Hardy
