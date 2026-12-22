import SCGDisplay
import GM.TripleMatch
import GM.BridgeClique

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

/-- One isolated root symbol and one copy of the three-terminal labels. -/
inductive Ink (p : ℕ)
  | root
  | marked (v : CutNode p)

namespace Ink
def compares : Ink p → Ink p → Prop
  | .root, .root => True
  | .marked a, .marked b => CutNode.rel a b
  | _, _ => False

instance : Preorder (Ink p) where
  le := compares
  le_refl v := by
    cases v with
    | root => trivial
    | marked a => exact Number.Fits.refl _
  le_trans := by
    rintro (_|a) (_|b) (_|c) x y <;> simp only [compares] at *
    exact CutNode.rel.trans x y

def available (Y : Family P (CutNode p)) : Family P (Ink p) where
  on s i := match i with
    | .root => True
    | .marked v => Y.on s v
  grow := by
    intro s t i h a
    cases i
    · trivial
    exact Y.grow h a
end Ink

def plate (x : LargeCore p) : Triple x.plan.n (Ink p) where
  socket := x.socket
  inj := x.socket_inj
  label
    | none => .root
    | some i => .marked (x.plan.child i)

abbrev patch (x : LargeCore p) := (plate x).patch

theorem no_clique (x : LargeCore p) :
    ¬GM20.HasCliqueMinor (patch x).G.toHypergraph (lineLimit p) :=
  fun h => x.omit_joints (Triple.clique (T := plate x) h)

theorem root_key (x y : LargeCore p) (i j)
    (a : (plate x).label i ≤ (plate y).label j) :
    (i = none ↔ j = none) := by
  cases i <;> cases j <;> simp
  all_goals exact (show False from a).elim

theorem told (a : (active Y).on s x) (e : Option ℕ) :
    (Ink.available Y).on s ((patch x).φ e) := by
  change (Ink.available Y).on s ((plate x).label (locate x.plan.n e))
  cases locate x.plan.n e with
  | none => trivial
  | some i => exact active_child a i

theorem unpack (b : Simulated (patch x) (patch y)) :
    ∃ φ, Nonempty (Layout x y φ) ∧ ∀ i, CutNode.rel (x.plan.child i) (y.plan.child (φ i)) := by
  obtain ⟨f,g,r⟩ := b
  obtain ⟨φ,inj,e⟩ := Triple.root_iff r.1 (root_key x y)
  refine ⟨φ,⟨?_⟩,fun i => Triple.aligned_label r.1 (e (some i))⟩
  exact {
    inj := inj
    branch := f
    support := fun {_} h => r.1.vertex_subset _ h
    separate := fun {_ _} z w h => r.1.vertex_disjoint _ z _ w h
    connect := fun {_} h => Triple.joined_at r e h
    atPosition := fun i b => Triple.at_index r.1 (e i) b
  }

def embeds (x y : LargeCore p) := ∃ d : x.Display, ∃ c : y.Display,
  Simulated (patch d.adjust) (patch c.adjust)

theorem recover (k : embeds x y) : relates x y := by
  obtain ⟨d,c,g⟩ := k
  obtain ⟨φ,⟨a⟩,r⟩ := unpack g
  exact d.recover (a.related r)

/-- Quantitative input with only one unrestricted family of child labels. -/
def BoundInput (p : ℕ) :=
  ∀ ⦃j⦄, j ≤ 3 → ∀ ⦃P : Frame j⦄ (Y : Family P (CutNode p)), Light Y CutNode.rel →
    Fixed (active Y) embeds

theorem toCore (h : BoundInput p) : LargeCore.Bound p := by
  intro j l P Y a
  exact (h l Y a).rename (f := id) (fun _ _ e => e) (fun _ _ _ _ _ e => recover e)

#print axioms no_clique
#print axioms unpack
#print axioms toCore

end
end SCG.GMT
