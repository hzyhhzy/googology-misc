import GM.WholeWires
import GM.LegalEnds
import GM.Shift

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

def num (x : LargeCore p) (d : Dart (Option x.index)) : ℕ := x.socket d.1 d.2

theorem num_eq : num x d = num x e ↔ d = e ∨ d = x.graph.mate e :=
  socket_eq

theorem num_edges (x : LargeCore p) : Link.Edges x.graph (num x) := ⟨num_eq⟩

def branch (l : Ties x.graph y.graph c c') (a : ℕ) : Set ℕ :=
  {b | ∃ d, num x d = a ∧ b ∈ num y '' l.whole d}

theorem eval (l : Ties x.graph y.graph c c') (d : Dart (Option x.index)) :
    branch l (num x d) = num y '' l.whole d := by
  ext b
  constructor
  · rintro ⟨e,h,m⟩
    rcases num_eq.mp h with rfl|rfl
    · exact m
    rwa [l.whole_rev] at m
  exact fun h => ⟨_,rfl,h⟩

theorem disjoint (l : Ties x.graph y.graph c c') {a b : ℕ} (n : a ≠ b) :
    Disjoint (branch l a) (branch l b) := by
  apply disjoint_left.mpr
  rintro _ ⟨d,rfl,z,h,rfl⟩ ⟨e,rfl,t,k,m⟩
  apply n
  apply num_eq.mpr
  rcases num_eq.mp m with rfl|rfl
  · exact l.meet h.1 k.1
  exact l.meet h.2 k.1

theorem hop (l : Ties x.graph y.graph c c') (a : ∀ i, l.φ i = Option.map φ i)
    (u w : Dart (Option y.index)) (e : l.freeStep u w) :
    Close (y.throughFree (range φ)) (num y u) (num y w) := by
  rcases e with ⟨e,b⟩|rfl
  · obtain ⟨i,k⟩ := u
    obtain ⟨j,t⟩ := w
    change i = j at e
    subst j
    cases i with
    | none => exact (b ⟨none,a none⟩).elim
    | some i =>
      refine Or.inr ⟨i,?_,k,t,rfl,rfl⟩
      rintro ⟨j,rfl⟩
      exact b ⟨some j,a _⟩
  exact Or.inl ((num_edges y).flip _).symm

theorem lift (l : Ties x.graph y.graph c c') (inj : Function.Injective φ)
    (a : ∀ i, l.φ i = Option.map φ i) (r : c none = c' none) :
    ∃ M : Shift x y φ, M.order = l.aim := by
  have rt : l.aim none = 1 := by
    rw [Ties.aim,a]
    change ((c' none).trans (c none).symm) = 1
    rw [r,Equiv.self_trans_symm]
    rfl
  refine ⟨⟨l.aim,rt,inj,branch l,?_,fun {_ _} _ _ => disjoint l,?_,?_⟩,rfl⟩
  · rintro _ _ _ ⟨_,_,w,_,rfl⟩
    exact y.joint w.1 w.2
  · rintro _ ⟨i,k,rfl⟩
    change Joined _ (branch l (num x (i,k)))
    rw [eval]
    exact (l.joined_whole (sound x) _).image _ (fun u _ v _ => hop l a u v)
  intro i k
  refine ⟨(i,k),rfl,l.target (i,k),l.full_end (sound x) _,?_⟩
  change y.socket (l.φ i) _ = _
  rw [a]
  rfl

#print axioms lift

end Restored

end
end SCG.GMT
