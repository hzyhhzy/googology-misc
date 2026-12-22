import SCGLargeCore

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
namespace CutNode

variable {p r : ℕ} {W Y : Family P (CutNode p)}

theorem nonleaves (h : LargeCore.Bound p) (k : j ≤ 3)
    (a : A → CutNode p) (d : ∀ x, Plan (a x))
    (w : Fixed W rel) (y : Light Y rel) (z : ∀ s x, D.on s x → (a x).width = r)
    (u : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → W.on s y)
    (v : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → y.width = r → Y.on s y) :
    Fixed D (compareUsing a) := by
  let Q := fun x => 4 < (d x).n
  refine Fixed.casesOf Q ?_ ?_
  · let f := fun x : Subtype Q => (⟨a x.val,d x.val,x.property⟩ : LargeCore p)
    refine (h k Y y).rename (f := f) ?_ (fun _ _ _ _ _ g => LargeCore.restore g)
    intro s x b l e t
    exact v s x.val b l e (t.trans ((f x).level.symm.trans (z _ _ b)))
  exact few (D := D.cut (fun x => ¬Q x)) (n := 4) (fun x => a x.val)
    (fun x => d x.val) (fun x => Nat.le_of_not_gt x.property) w
    (fun s x => z s x.val) (fun s x => u s x.val)

theorem local_of_large (h : LargeCore.Bound p) : (layers p).Local rel 3 := by
  intro r _ b j l P D W Y w y z u v
  let leaf := fun x : CutNode p => x.side.Subsingleton
  refine Fixed.casesOf leaf ?_ ?_
  · exact leaves (D := D.cut leaf) Subtype.val Subtype.property (fun s x => z s x.val)
  exact nonleaves (D := D.cut (fun x => ¬leaf x)) h (l.trans b) Subtype.val
    (fun x => Classical.choice (has_plan x.property)) w y (fun s x => z s x.val)
    (fun s x => u s x.val) (fun s x => v s x.val)

end CutNode

theorem bound_of_cores {p : ℕ} (h : LargeCore.Bound p) :
    ∃ β < candidate, Bounded (excluded p) β :=
  (free_fixed (connected_fixed (CutNode.fragments_fixed (CutNode.local_of_large h)))).strict

/-- This implication includes well-foundedness and the three numerical equalities. -/
theorem of_large_cores (h : ∀ p, LargeCore.Bound p) : Exact :=
  exact_iff_noK.mpr (fun p => bound_of_cores (h p))

#print axioms bound_of_cores
#print axioms of_large_cores

end
end SCG.Upper
