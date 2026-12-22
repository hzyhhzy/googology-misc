import SCGCoreGraph
import SCGCubicKFour

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
open Graph

variable {p : ℕ}

theorem LargeCore.four (x : LargeCore p) :
    Nonempty (Minor (Clique (Fin 4)) x.graph.Adj) :=
  x.linked.four x.full ((by decide : 2 ≤ 5).trans_lt x.enough)

theorem LargeCore.empty (h : p ≤ 4) (x : LargeCore p) : False := by
  let f := Fin.castLE h
  have inj : Function.Injective f := fun _ _ d =>
    Fin.ext (congrArg (fun i : Fin 4 => i.val) d)
  let a : Minor (Clique (Fin p)) (Clique (Fin 4)) :=
    singletonMinor _ f inj (fun _ _ b => Or.inr (inj.ne b))
  exact x.omitK ⟨a.comp x.four.some⟩

/-- No exceptional decomposition theorem is required up to K4. -/
theorem small_excluded (h : p ≤ 4) : ∃ β < candidate, Bounded (excluded p) β := by
  apply bound_of_cores
  intro j l P Y b
  exact Fixed.vacuous _ (fun _ x => (x.empty h).elim)

theorem exact_iff_large_excluded :
    Exact ↔ ∀ p : ℕ, 5 ≤ p → ∃ β < candidate, Bounded (excluded p) β := by
  rw [exact_iff_noK]
  exact ⟨fun h p _ => h p,fun h p => if k : 5 ≤ p then h p k else small_excluded (by omega)⟩

theorem of_cores_above_four (h : ∀ p : ℕ, 5 ≤ p → LargeCore.Bound p) : Exact :=
  exact_iff_large_excluded.mpr (fun p l => bound_of_cores (h p l))

#print axioms small_excluded
#print axioms exact_iff_large_excluded
#print axioms of_cores_above_four

end
end SCG.Upper
