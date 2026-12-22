import GM.Motion

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Motion
open Set
variable {α β : Type} {i : α → β} (A : Motion α)

def carry (i : α → β) (p : Spin) (y : β) :=
  if h : y ∈ range i then i (A.act p h.choose) else y

theorem sent (a : Function.Injective i) (p : Spin) (x : α) :
    A.carry i p (i x) = i (A.act p x) := by
  have h : i x ∈ range i := mem_range_self _
  rw [carry,dite_eq_left h,a h.choose_spec]

def region (i : α → β) (y : β) := ∃ x, i x = y ∧ A.active x

theorem source (a : Function.Injective i) (x : α) : A.region i (i x) ↔ A.active x := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨t,e,b⟩
  rwa [← a e]

def push (i : α → β) (a : Function.Injective i) : Motion β where
  active := A.region i
  act := A.carry i
  one y := by
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [sent _ a,A.one]
    exact dite_eq_right h
  comp p q y := by
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [sent _ a,sent _ a,sent _ a,A.comp]
    simp [carry,h]
  stays p y := by
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [sent _ a,source _ a,source _ a,A.stays]
    simp [carry,h]
  still p y h := by
    by_cases g : y ∈ range i
    · obtain ⟨x,rfl⟩ := g
      rw [sent _ a,A.still _ _ (mt (A.source a x).mpr h)]
    exact dite_eq_right g

theorem pushed (a : Function.Injective i) : A.Extends (A.push i a) i :=
  fun x => ⟨A.source a x,fun p => A.sent a p x⟩

#print axioms pushed
end Motion

end
end SCG.GMT
