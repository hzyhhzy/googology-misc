import SCGLeafFit
import SCGConnectedBound
import SCGClassify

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

structure Fragment (p : ℕ) where
  host : Connected p
  side : Set (Fin host.n)
  ok : host.graph.Shore side
  number : Number host.graph side

variable {p : ℕ}

namespace Fragment

abbrev width (x : Fragment p) := x.host.graph.width x.side
abbrev size (x : Fragment p) := mass x.side

theorem pos (x : Fragment p) : 0 < x.width :=
  positive_width x.host.joined x.ok.joined.some x.ok.out

theorem small (x : Fragment p) : x.width ≤ 3 := x.ok.small

def rel (x y : Fragment p) := x.number.Fits y.number

theorem rel.trans {x y z : Fragment p} (h : rel x y) (k : rel y z) : rel x z :=
  Number.Fits.trans h k

theorem leaf {x y : Fragment p} (m : x.side.Subsingleton) (n : y.side.Subsingleton)
    (h : x.width = y.width) : rel x y :=
  x.number.leaf y.number x.host.simple m n y.ok.joined.some h

end Fragment

def large (x : Connected p) := ¬(Set.univ : Set (Fin x.n)).Subsingleton

abbrev Large (p : ℕ) := {x : Connected p // large x}

def splitTag (x : Large p) := (two_shores x.val.joined x.property).choose

theorem splitOK (x : Large p) (i : Bool) :
    x.val.graph.Shore (zoneOf Set.univ (splitTag x) i) :=
  (two_shores x.val.joined x.property).choose_spec i

def splitMap (x : Large p) : RegionMap x.val.graph Set.univ Bool where
  tag := splitTag x
  top := numbered _ _
  leg _ := numbered _ _
  size := by simp
  small i := (splitOK x i).small
  joined i := (splitOK x i).joined

def branch (x : Large p) (i : Bool) : Fragment p :=
  ⟨x.val,_,splitOK x i,(splitMap x).leg i⟩

theorem large_fixed (h : Fixed (allOf single (Fragment p)) Fragment.rel) :
    Fixed ((allOf single (Connected p)).cut large) (onCut connectedRel large) := by
  refine h.tagged (fun x => (splitMap x).table) branch (fun _ _ _ _ => trivial) ?_
  intro s x y _ _ k v
  obtain ⟨f,m,_⟩ := RegionMap.transfer (C := splitMap x) (D := splitMap y) k v
  exact ⟨f,⟨m⟩⟩

theorem connected_fixed (h : Fixed (allOf single (Fragment p)) Fragment.rel) :
    Fixed (allOf single (Connected p)) connectedRel := by
  refine Fixed.casesOf large (large_fixed h) ?_
  refine (Fixed.finite (allOf single Unit) Eq (fun _ => rfl)).rename
    (f := fun _ => ()) (fun _ _ _ => trivial) ?_
  intro s x y _ _ _
  obtain ⟨_,f,m,_⟩ := (x.val.graph.numbered Set.univ).leaf (y.val.graph.numbered Set.univ)
    x.val.simple (not_not.mp x.property) (not_not.mp y.property) y.val.joined.some (by simp)
  exact ⟨f,⟨m⟩⟩

theorem of_fragments (h : ∀ p : ℕ, Fixed (allOf single (Fragment p)) Fragment.rel) : Exact :=
  of_connected fun p => connected_fixed (h p)

#print axioms of_fragments

end
end SCG.Upper
