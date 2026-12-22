import SCGConcentrate
import SCGAddresses

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
abbrev Corner := Fin 4
abbrev Port (C : Type) := C × Corner

structure Quad (C : Type) where
  other : Port C → Port C
  invol : Function.Involutive other
  across : ∀ p, (other p).1 ≠ p.1

namespace Quad
variable {C : Type} {B : Quad C} {p q : Port C} {u : C}
open Drum

@[simp] theorem double (B : Quad C) (p : Port C) : B.other (B.other p) = p := B.invol _

theorem diff (B : Quad C) (p : Port C) : B.other p ≠ p :=
  fun e => B.across p (congrArg Prod.fst e)

def mate (B : Quad C) : Dart (Port C) → Dart (Port C)
  | (p,i) => if i = 0 then ((p.1,next p.2),1) else
    if i = 1 then ((p.1,prev p.2),0) else (B.other p,2)

def graph (B : Quad C) : Graph (Port C) where
  mate := mate B
  flip := by
    rintro ⟨⟨x,i⟩,k⟩
    rcases slot_cases k with rfl|rfl|rfl <;> simp [mate]

@[simp] theorem edge0 (B : Quad C) (x : C) (i : Corner) :
    B.graph.mate ((x,i),0) = ((x,next i),1) := rfl
@[simp] theorem edge1 (B : Quad C) (x : C) (i : Corner) :
    B.graph.mate ((x,i),1) = ((x,prev i),0) := rfl
@[simp] theorem edge2 (B : Quad C) (p : Port C) : B.graph.mate (p,2) = (B.other p,2) := rfl

theorem full (B : Quad C) : B.graph.Full := by
  rintro ⟨⟨x,i⟩,k⟩
  rcases slot_cases k with rfl|rfl|rfl
  · exact fun e => next_ne (by decide) i (congrArg Prod.snd (show (x,next i) = (x,i) from e))
  · exact fun e => prev_ne (by decide) i (congrArg Prod.snd (show (x,prev i) = (x,i) from e))
  exact B.across _ ∘ congrArg Prod.fst

def Out (B : Quad C) (s : Set C) (p : Port C) := p.1 ∈ s ∧ (B.other p).1 ∉ s

variable [Fintype C]
def rim (B : Quad C) (s : Set C) : Finset (Port C) := univ.filter (B.Out s)
def cost (B : Quad C) (s : Set C) := (B.rim s).card

@[simp] theorem mem_rim {s : Set C} : p ∈ B.rim s ↔ B.Out s p := by simp [rim]

@[simp] theorem cost_compl (B : Quad C) (s : Set C) : B.cost sᶜ = B.cost s := by
  apply card_bij (fun p _ => B.other p)
  · simp [Out,and_comm]
  · exact fun _ _ _ _ e => B.invol.injective e
  exact fun p h => ⟨B.other p,by simpa [Out,and_comm] using h,B.invol p⟩

def Strong (B : Quad C) := ∀ s : Set C, B.cost s ≤ 3 → s = ∅ ∨ sᶜ = ∅

open scoped Fin.CommRing

theorem even_cost (B : Quad C) (s : Set C) : ∑ _p ∈ B.rim s, (1 : Bit) = 0 := by
  let T := univ.filter (fun p : Port C => p.1 ∈ s ∧ (B.other p).1 ∈ s)
  have h : ∑ _p ∈ T, (1 : Bit) = 0 := by
    apply sum_involution (fun p _ => B.other p)
    · exact fun _ _ => Bit.twice _
    · exact fun p _ _ => B.diff p
    · intro p x; simpa [T,and_comm] using x
    exact fun p _ => B.invol p
  have d : Disjoint T (B.rim s) := disjoint_left.mpr fun _ x y =>
    (mem_rim.mp y).2 (mem_filter.mp x).2.2
  have e : T ∪ B.rim s = univ.filter (fun p : Port C => p.1 ∈ s) := by
    ext p
    simp [T,Out,← and_or_left]
    exact fun _ => em _
  rw [← zero_add (∑ _p ∈ B.rim s, (1 : Bit)),← h,← sum_union d,e,sum_filter,
    Fintype.sum_prod_type,h]
  apply sum_eq_zero
  intro i _
  have a : (4 : Bit) = 0 := by decide
  by_cases k : i ∈ s <;> simp [k,Corner,a]

theorem not_three (B : Quad C) (s : Set C) : B.cost s ≠ 3 := by
  intro e
  have h := B.even_cost s
  rw [sum_const,show (B.rim s).card = 3 from e] at h
  exact (by decide : (3:ℕ) • (1:Bit) ≠ 0) h

#print axioms not_three

end Quad

end
end SCG.Graph
