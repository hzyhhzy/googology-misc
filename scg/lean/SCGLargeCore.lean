import SCGFew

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

/-- A rooted cubic core, obtained by contracting the cells of one division.
The external cell is implicit. -/
structure LargeCore (p : ℕ) where
  parent : CutNode p
  plan : parent.Plan
  many : 4 < plan.n

namespace LargeCore
variable {p : ℕ} {x y : LargeCore p}

abbrev index (x : LargeCore p) := Fin x.plan.n

abbrev core (x : LargeCore p) := x.plan.map.base.core

abbrev Leg (x : LargeCore p) := ∀ i : x.index,
  Number x.parent.host.graph (zoneOf x.parent.side x.plan.tag i)

theorem level (x : LargeCore p) : x.parent.width = 3 := x.plan.div.above x.many

theorem child_level (x : LargeCore p) (i) : (x.plan.child i).width = 3 :=
  x.plan.div.below x.many i

def active (Y : Family P (CutNode p)) : Family P (LargeCore p) where
  on s x := ∀ z, (CutNode.layers p).edge x.parent z → z.width = 3 → Y.on s z
  grow u h z a b := Y.grow u (h z a b)

theorem active_child {Y : Family P (CutNode p)} (a : (active Y).on s x) (i : x.index) :
    Y.on s (x.plan.child i) := a _ (x.plan.edge i) (x.child_level _)

/-- Any choice of the children's numberings is legitimate for restoring a
model, provided the same choice is used in both the core and the labels. -/
def relates (x y : LargeCore p) : Prop :=
  ∃ φ, ∃ m : Model x.core y.core φ,
    x.parent.trace.num.Align y.parent.trace.num m.net ∧
    ∃ L : x.Leg, ∃ T : y.Leg, alignCells L T m ∧ ∀ i, (L i).Fits (T (φ i))

theorem restore (h : relates x y) : CutNode.rel x.parent y.parent := by
  obtain ⟨φ,m,k,L,T,l,v⟩ := h
  obtain ⟨f,a,b⟩ := combine_cells y.plan.map.joined y.plan.map.small m l v
  exact ⟨x.level.trans y.level.symm,f,a,fun _ _ p q r => b (k p q r)⟩

/-- Only this one transport bound is needed for large divisions. -/
def Bound (p : ℕ) : Prop :=
  ∀ ⦃j⦄, j ≤ 3 → ∀ ⦃P : Frame j⦄ (Y : Family P (CutNode p)), Light Y CutNode.rel →
    Fixed (active Y) relates

theorem of_exact_order (x y : LargeCore p) (φ)
    (m : Model x.core y.core φ) (r : x.parent.trace.num.Align y.parent.trace.num m.net)
    (a : alignCells x.plan.map.leg y.plan.map.leg m)
    (u : ∀ i, CutNode.rel (x.plan.child i) (y.plan.child (φ i))) : relates x y :=
  ⟨φ,m,r,_,_,a,u⟩

#print axioms restore
end LargeCore

end
end SCG.Upper
