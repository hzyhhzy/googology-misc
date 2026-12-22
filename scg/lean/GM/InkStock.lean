import GM.MarkedShell

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open Set SCG.Graph
namespace Ink
variable {X Z : Set (CutNode p)} {n : ℕ}

def bucket (X : Set (CutNode p)) : Set (Ink p) := {root} ∪ marked '' X

theorem bucket_wqo (m : X.PartiallyWellOrderedOn CutNode.rel) :
    (bucket X).PartiallyWellOrderedOn (· ≤ ·) := by
  have l : ({root} : Set (Ink p)).PartiallyWellOrderedOn (· ≤ ·) := by
    rw [partiallyWellOrderedOn_iff_exists_lt]
    intro x h
    refine ⟨0,1,Nat.zero_lt_one,?_⟩
    rw [mem_singleton_iff.mp (h 0),mem_singleton_iff.mp (h 1)]
  apply l.union
  rw [partiallyWellOrderedOn_iff_exists_lt]
  intro x h
  choose a g y using h
  obtain ⟨i,j,r,c⟩ := partiallyWellOrderedOn_iff_exists_lt.mp m a g
  exact ⟨i,j,r,by rw [← y i,← y j]; exact c⟩

theorem stock (m : X.PartiallyWellOrderedOn CutNode.rel) :
    WellQuasiOrderedLE (bucket X) := by
  refine ⟨fun f => ?_⟩
  exact partiallyWellOrderedOn_iff_exists_lt.mp (bucket_wqo m) (fun i => (f i).val)
    (fun i => (f i).property)

def children (X : Set (CutNode p)) :=
  {y | ∃ x ∈ X, (CutNode.layers p).edge x y}

def amount (x : CutNode p) : GM20.Discrete (Fin 4) :=
  (⟨x.width,Nat.lt_succ_of_le x.ok.small⟩ : Fin 4)

theorem leaves (p : ℕ) :
    {x : CutNode p | x.side.Subsingleton}.PartiallyWellOrderedOn CutNode.rel := by
  have := GM20.wqo_discrete (Fin 4)
  rw [partiallyWellOrderedOn_iff_exists_lt]
  intro x g
  obtain ⟨i,j,r,c⟩ := wellQuasiOrdered_le (fun i => amount (x i))
  exact ⟨i,j,r,Fragment.leaf (x := (x i).forget) (y := (x j).forget) (g i) (g j)
    (congrArg Fin.val (show (amount (x i) : Fin 4) = amount (x j) from c))⟩

def schemes (X : Set (CutNode p)) (n : ℕ) := {x ∈ X | Nonempty (CutNode.Scheme x n)}

theorem schemes_wqo (m : (children X).PartiallyWellOrderedOn CutNode.rel) (n : ℕ) :
    (schemes X n).PartiallyWellOrderedOn CutNode.rel := by
  have := stock m
  have := GM20.wqo_discrete (Fin 4)
  have := GM20.wqo_discrete (Socket (Fin n) → Socket (Fin n) → Prop)
  rw [partiallyWellOrderedOn_iff_exists_lt]
  intro x g
  let z i := (g i).2.some
  let b (i : ℕ) (k : Fin n) : bucket (children X) :=
    ⟨marked ((z i).atSlot k),Or.inr ⟨_,⟨x i,(g i).1,(z i).plan.edge k⟩,rfl⟩⟩
  let a (i : ℕ) : GM20.Discrete (Socket (Fin n) → Socket (Fin n) → Prop) := (z i).table
  obtain ⟨i,j,r,c⟩ := wellQuasiOrdered_le (fun i => (amount (x i),a i,b i))
  exact ⟨i,j,r,(z i).fits (z j) c.2.1
    (congrArg Fin.val (show (amount (x i) : Fin 4) = amount (x j) from c.1)) (fun t => c.2.2 t)⟩

#print axioms schemes_wqo

end Ink

end
end SCG.GMT
