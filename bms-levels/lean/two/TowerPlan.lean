import TowerStages
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-- k counts the stages inside the outer one. The outer high edge may be absent. -/
structure Plan where
  base : Nat
  k : Nat
  outer : Bool
  deriving Repr, DecidableEq

def Plan.levels (C : Plan) := C.k + 1
def Plan.Valid (C : Plan) := 2 ≤ C.base
def Plan.Web (C : Plan) := C.base = 2 ∨ C.base = 4
def Plan.inputSize (C : Plan) := C.base + 6*C.levels - if C.outer then 2 else 0
def Plan.width (C : Plan) := (C.base+1)*4^C.levels - if C.outer then 3 else 1
def Plan.source (C : Plan) : Table 2 :=
  if C.outer then raw (src C.base C.k) 3 else src C.base C.levels
def Plan.output (C : Plan) : Table 2 :=
  if C.outer then blocks (dst C.base C.k) 4 else dst C.base C.levels

variable {C : Plan}

theorem Plan.Web.valid (w : C.Web) : C.Valid := by
  unfold Web at w
  unfold Valid
  omega

theorem Plan.source_n (C : Plan) : C.source.n=C.inputSize := by
  unfold source inputSize levels
  split <;> simp only [raw_n,src_n] <;> omega

theorem Plan.output_n (C : Plan) : C.output.n=C.width := by
  unfold output width levels
  split
  · rw [blocks_n,Nat.pow_succ,←Nat.mul_assoc,←dst_n]
    omega
  rw [←dst_n,Nat.add_sub_cancel]

theorem Plan.Valid.ordinary (w : C.Valid) : C.source.Ordinary := by
  unfold Plan.source
  split
  · exact (raw_tree (src_tree w _) _).plain
  exact (src_tree w _).plain

theorem Plan.Valid.normal [R : Rank 2] (w : C.Valid) : Normal C.source C.output := by
  unfold Plan.source Plan.output Plan.levels
  split
  · exact ⟨(blocks_good (dst_crown w _) _).standard,
      (same_blocks (src_tree w _) (dst_crown w _).tree (stages_same w _) 3).value⟩
  exact ⟨(dst_crown w _).good.standard,(stages_same w _).value⟩

end BM.Table.Tower
