import GM.LinkNumber
import GM.Alternating
import GM.Unconditional

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

def planar (x : LargeCore p) := Cubic.plane (Cubic.sound x)

theorem nonplanar (h : ¬planar x) : (Ink.rigid x).ncard ≤ 2 :=
  (Lift.count x).trans ((Cubic.planar_or_two (Cubic.sound x) none).resolve_left h)

theorem nonplanar_bound (u : j ≤ 3) (h : Light Y CutNode.rel) :
    Fixed ((active Y).subset (fun x => ¬planar x)) relates :=
  (Ink.flexible u h 2).sub (fun _ _ k => ⟨k.1,nonplanar k.2⟩)

def PlaneBound (p : ℕ) : Prop :=
  ∀ ⦃j⦄, j ≤ 3 → ∀ ⦃P : Frame j⦄ (Y : Family P (CutNode p)), Light Y CutNode.rel →
    Fixed ((active Y).subset planar) relates

theorem whole_bound (l : PlaneBound p) : LargeCore.Bound p :=
  fun _ u _ Y d => (l u Y d).split (nonplanar_bound u d) planar
    (fun _ _ a b => ⟨a,b⟩) (fun _ _ a b => ⟨a,b⟩)

theorem exact_of_plane (g : ∀ p, 5 ≤ p → PlaneBound p) : Exact :=
  of_cores_above_four (fun p h => whole_bound (g p h))

theorem bms_of_plane (g : ∀ p, 5 ≤ p → PlaneBound p) :
    scgOrdinal = bmsOrdinal :=
  equality_iff.mpr (exact_of_plane g)

#print axioms nonplanar_bound
#print axioms exact_of_plane
#print axioms bms_of_plane

end
end SCG.GMT
