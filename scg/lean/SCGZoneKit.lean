import SCGExpr

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
namespace Zone
open Graph.Cylinder
variable {z v : Zone n} {s : z.Point} {b : Bool}
def pad := 64
abbrev D (z : Zone n) := loom pad z.init
abbrev Pt (z : Zone n) := z.D.Pt
abbrev Space (s : z.Point) := (z.D.stamp s).Space

def reserve (z : Zone n) (i : Fin 4) := z.D.cell (Tower.root z.init) ((z.D.stamp _).free i)

theorem reserve_inj (z : Zone n) : Function.Injective z.reserve :=
  fun _ _ h => Sum.inl.inj ((z.D.stamp _).spot_inj ((z.D.view _).inj h))

def Active (z : Zone n) (p : z.Pt) : Prop := p.2 ∉ (z.D.stamp p.1).noneAt
def code (z : Zone n) (p : z.Pt) : ℕ := (Fintype.equivFin z.Pt p).val
def openAt (z : Zone n) (k : ℕ) : Prop := ∃ p, z.Active p ∧ z.code p = k
def pin (z : Zone n) (k : ℕ) : z.Pt := if h : z.openAt k then h.choose else z.reserve 0

theorem code_inj (z : Zone n) : Function.Injective z.code :=
  fun _ _ h => (Fintype.equivFin z.Pt).injective (Fin.ext h)

theorem pin_spec (h : z.openAt k) : z.Active (z.pin k) ∧ z.code (z.pin k) = k := by
  rw [pin,dif_pos h]
  exact h.choose_spec

theorem open_code {p : z.Pt} (h : z.Active p) : z.openAt (z.code p) :=
  ⟨_,h,rfl⟩

theorem pin_code {p : z.Pt} (h : z.Active p) : z.pin (z.code p) = p :=
  z.code_inj (pin_spec (open_code h)).2

theorem inactive (z : Zone n) (i : Fin 4) : ¬z.Active (z.reserve i) :=
  fun m => m ⟨i,rfl⟩

theorem separate (z : Zone n) (k : ℕ) (h : z.openAt k) (i : Fin 4) :
    z.pin k ≠ z.reserve i :=
  fun e => z.inactive i (e ▸ (pin_spec h).1)

theorem safe (s : z.Point) (x : Cell (Scale.m (z.D.budget s)) ⊕ Bool) :
    z.Active (z.D.cell s ((z.D.stamp s).pay x)) :=
  fun p => Set.disjoint_left.mp (z.D.stamp s).split p ⟨x,rfl⟩

theorem bulk (z : Zone n) :
    Bulk {p | p ≠ z.reserve 0 ∧ ∀ k, z.openAt k → p ≠ z.pin k} := by
  have ok (i : Fin 4) (e : i ≠ 0) :
      z.reserve i ≠ z.reserve 0 ∧ ∀ k, z.openAt k → z.reserve i ≠ z.pin k :=
    ⟨fun h => e (z.reserve_inj h),fun k h => (z.separate k h i).symm⟩
  apply Bulk.of_three (a := z.reserve 1) (b := z.reserve 2) (c := z.reserve 3)
  all_goals first | exact ok _ (by decide) | exact fun e => (by decide : _ ≠ _) (z.reserve_inj e)

def kit (n : ℕ) : Kit (Pt (n := n)) where
  part z := z.D.graph
  up z := z.reserve 0
  pin z := z.pin
  openAt z := z.openAt
  full z := z.D.full
  cyclic z := z.D.cyclic
  free z := z.bulk
  separate z k h := z.separate k h 0
  distinguish z _ _ h g e := (pin_spec h).2.symm.trans
    ((congrArg z.code e).trans (pin_spec g).2)

#print axioms kit
end Zone

end
end SCG.Relay
