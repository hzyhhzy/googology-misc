import GM.FullCopy
import Mathlib.Order.Extension.Well

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Maximum
open Buchholz Upper Ordinal
open scoped Ordinal
variable {X : Type} {R : X → X → Prop} {a b c d : O}

/-- A concrete quotient of the graph quasi-order.
A class is represented by the set of all graphs below it. -/
abbrev Classes (R : X → X → Prop) := Set.range (fun x => {u | R u x})

def project (R : X → X → Prop) (x : X) : Classes R := ⟨_,x,rfl⟩

def pick (v : Classes R) : X := v.property.choose

theorem project_pick (v : Classes R) : project R (pick v) = v :=
  Subtype.ext v.property.choose_spec

theorem project_le (r : ∀ x, R x x) (t : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (x y : X) : project R x ≤ project R y ↔ R x y :=
  ⟨fun h => h (show x ∈ (project R x).val from r x),fun h _ e => t e h⟩

theorem project_eq (r : ∀ x, R x x) (t : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (x y : X) : project R x = project R y ↔ R x y ∧ R y x := by
  rw [le_antisymm_iff,project_le r t,project_le r t]

def Extends (R : X → X → Prop) (s : Classes R → Classes R → Prop) :=
  ∀ ⦃x y⦄, R x y → ¬s (project R y) (project R x)

variable [IsWellFounded _ (Next R)]

theorem any_extension_wf (s : Classes R → Classes R → Prop)
    (tr : ∀ ⦃x y z⦄, s x y → s y z → s x z) (h : Extends R s) :
    WellFounded s := by
  have go (l : List X) (v : Classes R) (u : ∀ y ∈ l, s v (project R y)) : Acc s v := by
    induction l using (IsWellFounded.wf (r := Next R)).induction generalizing v with
    | h l ih =>
      have step : Next R (pick v :: l) l := by
        refine ⟨_,rfl,?_⟩
        intro y m p
        exact h p (by rw [project_pick]; exact u y m)
      refine Acc.intro v fun w e => ih _ step w ?_
      intro y m
      rcases List.mem_cons.mp m with rfl|b
      · rwa [project_pick]
      exact tr e (u _ b)
  exact ⟨fun v => go [] v (by simp)⟩

theorem any_extension_le (s : Classes R → Classes R → Prop)
    [IsWellOrder _ s] (h : Extends R s) : type s ≤ mot R := by
  refine linear_lower s pick ?_
  intro x y u
  have p := h u
  rwa [project_pick,project_pick] at p

#print axioms project_eq
#print axioms any_extension_wf
#print axioms any_extension_le

end Maximum

end
end SCG.GMT
