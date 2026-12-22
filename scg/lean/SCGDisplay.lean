import SCGTraceChoice
import SCGJointLine

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
open Graph Incidence
namespace LargeCore
variable {p : ℕ} {x y z : LargeCore p}

/-- A child order is available if it gives a rooted model in the parent.
Such models are chosen separately, never required to be simultaneous. -/
structure Display (x : LargeCore p) where
  leg : x.Leg
  allowed : ∀ i, (leg i).Fits x.parent.trace.num

theorem child_width (x : LargeCore p) (i) :
    x.host.width (zoneOf x.parent.side x.plan.tag i) = x.host.width x.parent.side :=
  (x.child_level i).trans x.level.symm

def original (x : LargeCore p) : x.Display where
  leg := x.plan.map.leg
  allowed i := (x.plan.keep i).at_equal (x.child_width i)

namespace Display
variable (d : x.Display)

def adjust : LargeCore p where
  parent := x.parent
  plan := {
    n := x.plan.n
    tag := x.plan.tag
    div := x.plan.div
    sub i := (x.plan.sub i).replace (d.leg i)
    keep i := (x.plan.keep i).replaced (x.child_width i) (d.allowed i)
  }
  many := x.many

theorem active_adjust {Y : Family P (CutNode p)} (h : (active Y).on s x) :
    (active Y).on s d.adjust := h

theorem inside {Y : Family P (CutNode p)} (h : (active Y).on s x) (i : x.index) :
    Y.on s (d.adjust.plan.child i) :=
  active_child (d.active_adjust h) _

theorem recover {c : y.Display} (h : relates d.adjust c.adjust) : relates x y := h

end Display

def compared (x y : LargeCore p) :=
  ∃ (d : x.Display) (c : y.Display) (φ : x.index → y.index),
    Nonempty (Layout d.adjust c.adjust φ) ∧
    ∀ i, CutNode.rel (d.adjust.plan.child i) (c.adjust.plan.child (φ i))

theorem compared.restore (h : compared x y) : relates x y := by
  obtain ⟨d,c,φ,⟨a⟩,b⟩ := h
  exact d.recover (a.related b)

theorem of_compared
    (h : ∀ ⦃j⦄, j ≤ 3 → ∀ ⦃P : Frame j⦄ (Y : Family P (CutNode p)), Light Y CutNode.rel →
      Fixed (active Y) compared) : Bound p := by
  intro j l P Y a
  exact (h l Y a).rename (f := id) (fun _ _ e => e) (fun _ _ _ _ _ e => e.restore)

#print axioms of_compared
#print axioms Display.inside

end LargeCore

end
end SCG.Upper
