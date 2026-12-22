import SCGQuadCut

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
class Size (n : ℕ) : Prop where
  low : 4 ≤ n
  even : n % 2 = 0

variable [Size n]

theorem low (n : ℕ) [Size n] : 4 ≤ n := Size.low
theorem even (n : ℕ) [Size n] : n % 2 = 0 := Size.even

def first (n : ℕ) [Size n] : Fin n := ⟨0,by have := low n; omega⟩
def last (n : ℕ) [Size n] : Fin n := ⟨n-1,by have := low n; omega⟩

@[simp] theorem first_val (n : ℕ) [Size n] : (first n).val = 0 := rfl
@[simp] theorem last_val (n : ℕ) [Size n] : (last n).val = n-1 := rfl

def twin (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val+1 else i.val-1,by have := even n; split <;> omega⟩

@[simp] theorem twin_twin (i : Fin n) : twin (twin i) = i := by
  simp only [Fin.ext_iff,twin]
  split_ifs <;> omega

@[simp] theorem twin_ne (i : Fin n) : twin i ≠ i := by
  simp only [Fin.ext_iff,twin,ne_eq]
  split_ifs <;> omega

theorem twin_adj (i : Fin n) : Consecutive (twin i).val i.val := by
  simp only [Consecutive,twin]
  split_ifs <;> omega

abbrev Site (n : ℕ) := Port (Cell n)

def other : Site n → Site n
  | ((i,j),k) =>
    if k = 0 then
      if i = first n then ((i,twin j),0) else ((prev i,j),2)
    else if k = 1 then ((i,next j),3)
    else if k = 2 then
      if i = last n then ((i,twin j),2) else ((next i,j),0)
    else ((i,prev j),1)

theorem above {i : Fin n} (h : i ≠ first n) : prev i ≠ last n := by
  simp [Fin.ext_iff,prev] at *
  omega

theorem below {i : Fin n} (h : i ≠ last n) : next i ≠ first n := by
  have u : i.val ≠ n-1 := fun t => h (Fin.ext t)
  have e : i.val + 1 < n := by omega
  intro g
  have z : (next i).val = 0 := congrArg Fin.val g
  simp [next,e] at z

omit [Size n] in
theorem cases4 (i : Corner) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem invol : Function.Involutive (other (n := n)) := by
  rintro ⟨⟨i,j⟩,k⟩
  rcases cases4 k with rfl|rfl|rfl|rfl
  · by_cases e : i = first n
    · simp [other,e]
    simp [other,e,above e]
  · simp [other]
  · by_cases e : i = last n
    · simp [other,e]
    simp [other,e,below e]
  simp [other]

def quad (n : ℕ) [Size n] : Quad (Cell n) where
  other := other
  invol := invol
  across := by
    rintro ⟨⟨i,j⟩,k⟩
    have l : 2 ≤ n := by have := low n; omega
    rcases cases4 k with rfl|rfl|rfl|rfl <;>
      simp only [other] <;> split_ifs <;> simp [prev_ne l,next_ne l]

@[simp] theorem east (i j : Fin n) : (quad n).other ((i,j),1) = ((i,next j),3) := rfl
@[simp] theorem west (i j : Fin n) : (quad n).other ((i,j),3) = ((i,prev j),1) := rfl
@[simp] theorem north (i j : Fin n) (e : i ≠ first n) :
    (quad n).other ((i,j),0) = ((prev i,j),2) := by simp [quad,other,e]
@[simp] theorem south (i j : Fin n) (e : i ≠ last n) :
    (quad n).other ((i,j),2) = ((next i,j),0) := by simp [quad,other,e]
@[simp] theorem cap (j : Fin n) :
    (quad n).other ((first n,j),0) = ((first n,twin j),0) := by simp [quad,other]
@[simp] theorem floor (j : Fin n) :
    (quad n).other ((last n,j),2) = ((last n,twin j),2) := by simp [quad,other]

theorem vertical {i k : Fin n} (j : Fin n) (l : i.val+1 = k.val) :
    (quad n).other ((i,j),2) = ((k,j),0) := by
  have e : i ≠ last n := by simp [Fin.ext_iff]; omega
  rw [south i j e,next_of_val l]

#print axioms quad

end Cylinder

end
end SCG.Graph
