import GM.InkStock
import GraphMinor.GM20.Section10cProved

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

def big (X : Set (CutNode p)) := {x ∈ X | ∃ d : CutNode.Plan x, 4 < d.n}

theorem big_wqo (m : (children X).PartiallyWellOrderedOn CutNode.rel) :
    (big X).PartiallyWellOrderedOn CutNode.rel := by
  rw [partiallyWellOrderedOn_iff_exists_lt]
  intro f h
  choose d v using fun i => (h i).2
  let a (i : ℕ) : LargeCore p := ⟨f i,d i,v i⟩
  let label (i : ℕ) (e : Option ℕ) : bucket (children X) :=
    ⟨(patch (a i)).φ e,by
      change (plate (a i)).label (locate (a i).plan.n e) ∈ _
      cases locate (a i).plan.n e with
      | none => exact Or.inl rfl
      | some k => exact Or.inr ⟨_,⟨f i,(h i).1,(d i).edge k⟩,rfl⟩⟩
  obtain ⟨i,k,r,u,g,z⟩ := GM20.theorem_10_4_proof (stock m) (lineLimit p)
    (fun i => (patch (a i)).relabel (label i)) (fun i => (plate (a i)).free)
    (fun i => by
      ext v
      change v ∈ ([] : List ℕ) ↔ v ∈ (∅ : Set ℕ)
      simp)
    (fun i => no_clique (a i))
  have b : Simulated (patch (a i)) (patch (a k)) :=
    ⟨u,g,GM20.realizable_transfer z ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩ z.1.φ_le z.1.roots_length z.1.roots_mem⟩
  obtain ⟨φ,⟨l⟩,c⟩ := unpack b
  exact ⟨i,k,r,restore (l.related c)⟩

theorem local_wqo (p : ℕ) : (CutNode.layers p).LocalWqo CutNode.rel := by
  intro X m
  let D (n : ℕ) := {x ∈ X | ∃ d : CutNode.Plan x, d.n ≤ n}
  have w : ∀ n, (D n).PartiallyWellOrderedOn CutNode.rel := by
    intro n
    induction n with
    | zero =>
      apply (schemes_wqo m 0).mono
      rintro x ⟨a,d,e⟩
      exact ⟨a,⟨d.scheme (Nat.eq_zero_of_le_zero e)⟩⟩
    | succ n ih =>
      apply (ih.union (schemes_wqo m (n+1))).mono
      rintro x ⟨a,d,e⟩
      rcases e.eq_or_lt with l|l
      · exact Or.inr ⟨a,⟨d.scheme l⟩⟩
      exact Or.inl ⟨a,d,Nat.le_of_lt_succ l⟩
  apply ((leaves p).union ((w 4).union (big_wqo m))).mono
  intro x b
  by_cases s : x.side.Subsingleton
  · exact Or.inl s
  obtain ⟨d⟩ := CutNode.has_plan s
  rcases le_or_gt d.n 4 with l|l
  · exact Or.inr (Or.inl ⟨b,d,l⟩)
  exact Or.inr (Or.inr ⟨b,d,l⟩)

theorem cut_wqo (p : ℕ) : WellQuasiOrdered (CutNode.rel (p := p)) :=
  Layers.global_wqo (R := CutNode.rel) (CutNode.gap p) (local_wqo p) (fun x => x.ok.small)

instance wqo : WellQuasiOrderedLE (Ink p) := by
  refine ⟨fun f => ?_⟩
  apply partiallyWellOrderedOn_iff_exists_lt.mp
    (bucket_wqo (partiallyWellOrderedOn_univ_iff.mpr (cut_wqo p))) f
  intro i
  cases f i with
  | root => exact Or.inl rfl
  | marked a => exact Or.inr ⟨a,mem_univ _,rfl⟩

#print axioms wqo

end Ink

end
end SCG.GMT
