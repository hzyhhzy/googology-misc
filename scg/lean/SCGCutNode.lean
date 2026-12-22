import SCGTrace
import SCGFragment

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

structure CutNode (p : ℕ) where
  host : Connected p
  side : Set (Fin host.n)
  ok : host.graph.Shore side
  trace : host.graph.Trace side

namespace CutNode
variable {p : ℕ} {x y z : CutNode p}

abbrev width (x : CutNode p) := x.host.graph.width x.side
abbrev size (x : CutNode p) := mass x.side

def root (f : Fragment p) : CutNode p :=
  ⟨f.host,f.side,f.ok,Trace.root f.number f.ok.out⟩

def forget (x : CutNode p) : Fragment p := ⟨x.host,x.side,x.ok,x.trace.num⟩

def rel (x y : CutNode p) := x.trace.num.Fits y.trace.num

theorem rel.trans (h : rel x y) (k : rel y z) : rel x z := Number.Fits.trans h k

def points (x : CutNode p) (k : ℕ) (y : CutNode p) := x.trace.toNum k y.trace.num

theorem own (x : CutNode p) : x.points x.width x :=
  (x.trace.atNum _).mpr (.refl _)

def layers (p : ℕ) : Layers (CutNode p) where
  level := width
  size := size
  edge x y := y.size < x.size ∧ ∀ k, k ≤ y.width → ∀ z, x.points k z → y.points k z
  drop e := e.1

theorem move {k : ℕ} (h : (layers p).Path k x y) (l : k ≤ y.width)
    (u : x.points k z) : y.points k z := by
  induction h with
  | one a => exact a.2 _ l _ u
  | more a b _ ih => exact ih l (a.2 _ b _ u)

theorem gap (p : ℕ) : (layers p).gap rel := by
  intro x y z h l a
  change y.width = x.width at l
  have u : y.points x.width x := move h l.ge x.own
  rw [← l] at u
  exact rel.trans a ((y.trace.atNum _).mp u)

structure Plan (x : CutNode p) where
  n : ℕ
  tag : Fin x.host.n → Fin n
  div : x.host.graph.Division x.side tag
  sub : ∀ i, x.host.graph.Trace (zoneOf x.side tag i)
  keep : ∀ i, x.trace.keeps (sub i)

theorem has_plan (a : ¬x.side.Subsingleton) : Nonempty (Plan x) := by
  obtain ⟨n,σ,d⟩ := exists_division x.host.joined x.ok a
  choose l h using fun i =>
    x.trace.descend x.ok (d.branch i) Set.inter_subset_left (d.adjacent i)
  exact ⟨⟨n,σ,d,l,h⟩⟩

namespace Plan
variable (r : Plan x)

def child (i : Fin r.n) : CutNode p :=
  ⟨x.host,_,r.div.branch i,r.sub i⟩

theorem edge (i : Fin r.n) : (layers p).edge x (r.child i) :=
  ⟨r.div.drops i,fun _ w _ h => (r.keep i).toNum w h⟩

def map : RegionMap x.host.graph x.side (Fin r.n) where
  tag := r.tag
  top := x.trace.num
  leg i := (r.sub i).num
  size := x.ok.small
  small i := (r.div.branch i).small
  joined i := (r.div.branch i).joined

end Plan

theorem fragments_fixed (h : (layers p).Local rel 3) :
    Fixed (allOf single (Fragment p)) Fragment.rel := by
  have d := (layers p).fixed (R := rel) (gap p) h (fun x => x.ok.small) (fun x => x.forget.pos)
  exact d.rename (f := root) (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h)

#print axioms has_plan
#print axioms gap
#print axioms fragments_fixed
end CutNode

end
end SCG.Upper
