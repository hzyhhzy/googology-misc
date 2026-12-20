import TowerPlan
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-- For the two web bases there is at most one candidate modulo six. -/
def candidate (P : Table 2) : Plan :=
  let outer := decide (P.p 2 2 = 0)
  let n := P.n + if outer then 2 else 0
  ⟨n%6,n/6-1,outer⟩

def recognize (P : Table 2) : Option Plan :=
  let C := candidate P
  if (C.base=2 ∨ C.base=4) ∧ P=C.source then some C else none

variable {C : Plan}

theorem Plan.Valid.flag (w : C.Valid) : decide (C.source.p 2 2=0) = C.outer := by
  unfold Plan.source Plan.levels
  cases h : C.outer
  · simp only [Bool.false_eq_true,if_false,src,col_two _ (by decide : 0<2) (by decide)]
    decide
  have pn := (raw_tree (src_tree w C.k) 2).pos
  have e := start (show 1≤leaf.n from Nat.le_refl 1) pn (by decide : 0<2)
  simp only [leaf_n,if_neg (by decide : (2:Nat)≠1)] at e
  rw [if_pos rfl,raw,e];decide

theorem Plan.Web.identify (w : C.Web) : candidate C.source=C := by
  have len : C.source.n + (if C.outer then 2 else 0) = C.base + 6*(C.k+1) := by
    rw [source_n,inputSize,levels]
    split <;> omega
  unfold candidate
  rw [w.valid.flag]
  simp only [len]
  unfold Web at w
  have h : (C.base + 6*(C.k+1))%6=C.base := by omega
  have z : (C.base + 6*(C.k+1))/6-1=C.k := by omega
  rw [h,z]

theorem recognize_iff : recognize P=some C ↔ C.Web ∧ P=C.source := by
  simp only [recognize]
  constructor
  · split
    · rename_i eq
      intro v
      cases v
      exact eq
    · intro h;cases h
  rintro ⟨w,rfl⟩
  rw [w.identify]
  exact if_pos ⟨w,rfl⟩

end BM.Table.Tower
