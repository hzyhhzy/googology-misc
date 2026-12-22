import GM.GlobePrice
import GM.FoldCore
import GM.PlanarGoal

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open Cubic Set
namespace Restored
variable {c : Option x.index → Spin} {c' : Option y.index → Spin}
  {φ : x.index → y.index} {d e : Dart (Option x.index)} {u w : Dart (Option y.index)}
  {l : Ties x.graph y.graph c c'}

open Ink SCG.Buchholz

def children (Y : Family P (CutNode p)) : Family P (Ink p) :=
  Y.send marked (fun _ => True)

theorem ready (z : j ≤ 3) (e : Light Y CutNode.rel) :
    Paint.Bare.Core (available Y) (children Y) := by
  refine ⟨high_iff.mpr (ink_bound e.fixed),?_,?_⟩
  · rintro s _ ⟨v,u,_,rfl⟩
    exact u
  have le : κo j ≤ Ω₃ := by
    rcases z.eq_or_lt with rfl|v
    · exact le_rfl
    exact (level_lt v).le
  let g := Meter.ofLight e
  let h : Meter Y CutNode.rel Ω₃ := ⟨g.rank,fun s => (g.cap s).trans le,
    fun _ => Hull.cardinal (Ω_pos _) _⟩
  exact ⟨h.send (f := marked) (fun _ _ c => marked.inj c) _ (fun _ _ _ _ h => h)⟩

/-- The sphere has two possible orientations and the root has six
possible orders. These give a finite cover with a common label account. -/
def drawn (x : LargeCore p) (k : Bool × Spin) :=
  ∃ (m : Mosaic x.graph) (c : Option x.index → Spin), c none = k.2 ∧
    (∀ v, m.aligned (Mosaic.orient k.1) v (c v)) ∧
    ∀ v, v ≠ none → paths x.graph v none (c v)

theorem plan (a : planar x) : ∃ k, drawn x k := by
  obtain ⟨m⟩ := mosaic a
  obtain ⟨b,c,z,w⟩ := m.arrange none
  exact ⟨(b,c none),m,c,rfl,z,w⟩

theorem inside (a : (active Y).on s x) (c : Option x.index → Spin)
    (h : ∀ v, v ≠ none → paths x.graph v none (c v)) (v : Option x.index) :
    (children Y).on s (hue x c v) ∨
      (available Y).on s (hue x c v) ∧ root ≤ hue x c v := by
  cases v with
  | none => exact Or.inr ⟨trivial,le_rfl⟩
  | some i =>
    let d : x.Display := ⟨fun u => Lift.leg x u (c (some u)),
      fun u => Lift.fits (h _ (Option.some_ne_none _))⟩
    exact Or.inl ⟨_,d.inside a i,trivial,rfl⟩

theorem paid (z : j ≤ 3) (e : Light Y CutNode.rel) :
    Paid highCharge ((active Y).subset planar) relates := by
  have r := ready z e
  refine Paid.tile r.full.vis drawn ?_ (fun _ _ h => plan h.2)
  intro k
  refine (Mosaic.price r (Mosaic.orient k.1) root).represent
    (fun x y => ∃ (m : Mosaic x.graph) (c : Option x.index → Spin),
      c none = k.2 ∧ y = portrait x m c) ?_ ?_
  · rintro s x ⟨⟨h,_⟩,m,c,b,p,t⟩
    exact ⟨_,m.member c _ root p (rare x c) (inside h c t),m,c,b,rfl⟩
  rintro x y _ _ ⟨m,c,b,rfl⟩ ⟨n,d,f,rfl⟩ a
  exact restore (b.trans f.symm) a

theorem plane_bound (p : ℕ) : PlaneBound p :=
  fun _ a _ _ e => high_iff.mp (paid a e)

#print axioms ready
#print axioms paid
#print axioms plane_bound

end Restored

end
end SCG.GMT
