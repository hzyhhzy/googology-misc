import ParenOpen
import ParenRead
/-!
A concrete non-ancestral example. Both inequalities are certified
by embeddings after changing the copy count by at most one.
-/
namespace BM.Table
set_option autoImplicit false
variable {h : Nat} {P : Table h} [R : Rank h]

theorem Live.turn_equal (l : P.Live) : P ≈ʳ P.turn :=
  Parents.cofinal_eq l l.turn fun k => by
    rw [Nat.add_comm k 1]
    exact l.expand_add 1 k

namespace Parents
def loose : Table 3 := ofList 3 [[],[],[1,0,2]]
def looseStd : Table 3 := ofList 3 [[],[1],[2]]

theorem loose_cells : loose.toList = [[0,0,0],[0,0,0],[1,0,2]] := by decide +kernel
theorem loose_not_marked : ¬loose.Marked := by decide +kernel

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem loose_result [Rank 3] : looseStd.Standard ∧ loose ≈ʳ looseStd := by
  have l₀ : (diag 3 2).Live := by decide +kernel
  have st : looseStd.Standard := by
    have t := (diag_standard 3 2).lower l₀
    have e : (diag 3 2).lower.expand 2 = looseStd := by
      apply same_iff.mp
      decide +kernel
    rw [←e]
    exact t.expand (by decide +kernel) _
  have l : loose.Live := by decide +kernel
  have a : looseStd.Live := by decide +kernel
  have eq : loose ≈ʳ restart loose 1 := by
    apply restart_equal l (by decide +kernel) (by decide +kernel)
    intro r hr h
    change r < 3 at h
    have d : r = 1 ∨ r = 2 := by omega
    rcases d with rfl|rfl <;> decide +kernel
  have m : (restart loose 1).Marked := by decide +kernel
  have u : Emb (restart loose 1) looseStd.turn id := by decide +kernel
  have v : Emb looseStd (restart loose 1) (fun i => if i < 2 then i else i+1) := by
    decide +kernel
  exact ⟨st,eq.trans ⟨(u.rank (st.good.ordinary.marked.turn a)).trans a.turn_equal.2, v.rank m⟩⟩

end Parents
end BM.Table
