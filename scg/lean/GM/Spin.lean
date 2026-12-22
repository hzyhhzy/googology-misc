import GM.Classes

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

/-- A simultaneous re-enumeration of a three-element list and its label. -/
abbrev Spin := Equiv.Perm (Fin 3)

namespace Spin

variable {α β : Type} {l : List α} {m : List β} {p q : Spin}

def turn (p : Spin) (l : List α) : List α :=
  if h : l.length = 3 then
    List.ofFn (fun i : Fin 3 => l[(p i).val]'(h.symm ▸ (p i).isLt))
  else l

@[simp] theorem length (p : Spin) (l : List α) : (turn p l).length = l.length := by
  unfold turn
  split <;> simp_all

theorem at3 (p : Spin) (h : l.length = 3) (i : ℕ) (b : i < (turn p l).length) :
    (turn p l)[i] = l[(p ⟨i,by simpa [h] using b⟩).val]'(Nat.lt_of_lt_of_eq (Fin.isLt _) h.symm) := by
  unfold turn
  simp only [dite_eq_left h,List.getElem_ofFn]

theorem out (p : Spin) (h : l.length ≠ 3) : turn p l = l := by
  simp [turn,h]

@[simp] theorem one (l : List α) : turn 1 l = l := by
  by_cases h : l.length = 3
  · apply List.ext_getElem (length _ _)
    intro i b _
    rw [at3 _ h]
    rfl
  exact out _ h

theorem twice (p q : Spin) (l : List α) :
    turn p (turn q l) = turn (p.trans q) l := by
  by_cases h : l.length = 3
  · apply List.ext_getElem (by simp)
    intro i b c
    rw [at3 _ ((length _ _).trans h),at3 _ h,at3 _ h]
    rfl
  simp only [out _ h]

@[simp] theorem undo (p : Spin) (l : List α) : turn p.symm (turn p l) = l := by
  rw [twice,Equiv.symm_trans_self]
  exact one _

theorem mem₁ {x : α} (a : x ∈ turn p l) : x ∈ l := by
  unfold turn at a
  split at a
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
    exact List.getElem_mem _
  exact a

@[simp] theorem mem {x : α} : x ∈ turn p l ↔ x ∈ l :=
  ⟨mem₁, fun h => mem₁ (p := p.symm) (by rwa [undo])⟩

theorem nodup (p : Spin) (n : l.Nodup) : (turn p l).Nodup := by
  by_cases h : l.length = 3
  · unfold turn
    rw [dite_eq_left h,List.nodup_ofFn]
    intro i j e
    apply p.injective
    apply Fin.ext
    have t := List.nodup_iff_injective_get.mp n
    have a := t (show l.get ⟨(p i).val,_⟩ = l.get ⟨(p j).val,_⟩ from e)
    exact congrArg (@Fin.val l.length) a
  rwa [out _ h]

theorem forward (p : Spin) {x : α} {y : β} (eq : l.length = m.length)
    (w : MarchCorresponds (turn p l) (turn p m) x y) : MarchCorresponds l m x y := by
  by_cases h : l.length = 3
  · obtain ⟨i,b,c,rfl,rfl⟩ := w
    rw [at3 _ h,at3 _ (eq.symm.trans h)]
    exact ⟨_,_,_,rfl,rfl⟩
  rwa [out _ h,out _ (show m.length ≠ 3 from eq ▸ h)] at w

theorem same (p : Spin) (eq : l.length = m.length) :
    MarchCorresponds (turn p l) (turn p m) = MarchCorresponds l m := by
  funext x y
  apply propext
  refine ⟨forward _ eq,fun a => forward p.symm (by simpa using eq) ?_⟩
  rwa [undo,undo]

theorem grouped (p : Spin) (eq : l.length = m.length) :
    marchMapSubgraph (turn p l) (turn p m) = marchMapSubgraph l m := by
  funext δ
  apply SimpleGraph.Subgraph.ext
  · simp only [marchMapSubgraph,same p eq]
  simp only [marchMapSubgraph,same p eq]

#print axioms grouped
end Spin

end
end SCG.GMT
