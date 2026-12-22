import SCGCutNode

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
variable {p r n : ℕ} {W : Family P (CutNode p)} {x y : CutNode p}

def compareUsing (a : A → CutNode p) := fun x y => rel (a x) (a y)

structure Scheme (x : CutNode p) (n : ℕ) where
  tag : Fin x.host.n → Fin n
  div : x.host.graph.Division x.side tag
  sub : ∀ i, x.host.graph.Trace (zoneOf x.side tag i)
  keep : ∀ i, x.trace.keeps (sub i)

def Plan.scheme (d : Plan x) (w : d.n = n) : Scheme x n :=
  w ▸ (⟨d.tag,d.div,d.sub,d.keep⟩ : Scheme x d.n)

namespace Scheme
variable (d : Scheme x n)

def plan : Plan x := ⟨n,d.tag,d.div,d.sub,d.keep⟩

def table : Socket (Fin n) → Socket (Fin n) → Prop := d.plan.map.table

def atSlot (i : Fin n) := d.plan.child i

theorem fits (c : Scheme y n) (h : d.table = c.table) (k : x.width = y.width)
    (m : ∀ i, rel (d.atSlot i) (c.atSlot i)) : rel x y := by
  obtain ⟨f,z,u⟩ := RegionMap.transfer (C := d.plan.map) (D := c.plan.map) h m
  exact ⟨k,f,z,u⟩

end Scheme

theorem one_size (a : A → CutNode p) (d : ∀ x, Scheme (a x) n)
    (w : Fixed W rel) (z : ∀ s x, D.on s x → (a x).width = r)
    (u : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → W.on s y) :
    Fixed D (compareUsing a) := by
  refine w.tagged (fun x => (d x).table) (fun x => (d x).atSlot) ?_ ?_
  · exact fun s x h i => u s x h _ ((d x).plan.edge i)
  exact fun s x y h k v => (d x).fits (d y) v ((z s x h).trans (z s y k).symm)

/-- A bounded number of cells costs a finite product. -/
theorem few (a : A → CutNode p) (d : ∀ x, Plan (a x)) (b : ∀ x, (d x).n ≤ n)
    (w : Fixed W rel) (z : ∀ s x, D.on s x → (a x).width = r)
    (u : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → W.on s y) :
    Fixed D (compareUsing a) := by
  let f := fun x => (⟨(d x).n,Nat.lt_succ_of_le (b x)⟩ : Fin (n+1))
  apply Fixed.casesOnClass f
  intro i
  let B := {x : A // f x = i}
  let q : ∀ x : B, Scheme (a x.val) i.val :=
    fun x => (d x.val).scheme (congrArg Fin.val x.property)
  exact one_size (D := D.cut (fun x => f x = i)) (fun x : B => a x.val) q w
    (fun s x => z s x.val) (fun s x => u s x.val)

theorem leaves (a : A → CutNode p) (b : ∀ x, (a x).side.Subsingleton)
    (z : ∀ s x, D.on s x → (a x).width = r) : Fixed D (compareUsing a) :=
  (Fixed.finite (allOf P Unit) Eq (fun _ => rfl)).rename (f := fun _ => ())
    (fun _ _ _ => trivial) (fun s x y h k _ =>
      Fragment.leaf (x := (a x).forget) (y := (a y).forget) (b x) (b y)
        ((z s x h).trans (z s y k).symm))

#print axioms few
end CutNode

end
end SCG.Upper
