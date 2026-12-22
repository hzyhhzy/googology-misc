import GM.FoldWires
import GM.GlobeTies
import GM.InkWqo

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

open Ink

def hue (x : LargeCore p) (c : Option x.index → Spin) : Option x.index → Ink p
  | none => .root
  | some i => .marked (turn (c (some i)).symm (x.plan.child i))

theorem rare (x : LargeCore p) (c : Option x.index → Spin) :
    {v | root ≤ hue x c v}.Subsingleton := by
  have r : ∀ v, root ≤ hue x c v → v = none := by
    rintro (_|i) h
    · rfl
    exact (show False from h).elim
  exact fun u a v b => (r _ a).trans (r _ b).symm

theorem get_map (a : ∀ v, hue x c v ≤ hue y c' (l.φ v)) :
    ∃ φ : x.index → y.index, Function.Injective φ ∧ ∀ v, l.φ v = Option.map φ v := by
  have r : l.φ none = none := by
    have k := a none
    cases h : l.φ none with
    | none => rfl
    | some i => rw [h] at k; exact (show False from k).elim
  have p (i : x.index) : ∃ j, l.φ (some i) = some j := by
    cases h : l.φ (some i) with
    | none => exact (Option.some_ne_none i (l.inj (h.trans r.symm))).elim
    | some j => exact ⟨j,rfl⟩
  choose φ b using p
  refine ⟨φ,fun i j e => Option.some.inj (l.inj ?_),?_⟩
  · rw [b,b,e]
  rintro (_|i)
  · exact r
  exact b i

theorem adjust_order {v w : CutNode p} (k t : Spin)
    (a : CutNode.rel (turn k.symm v) (turn t.symm w)) :
    CutNode.rel (turn (t.trans k.symm) v) w := by
  have b : CutNode.rel (turn t (turn k.symm v)) (turn t (turn t.symm w)) :=
    Spin.spin_fits t (show (turn k.symm v).trace.num.Fits (turn t.symm w).trace.num from a)
  rw [turn_mul,turn_mul,Equiv.self_trans_symm] at b
  change CutNode.rel _ (turn 1 w) at b
  rwa [turn_one] at b

theorem related (l : Ties x.graph y.graph c c') (k : c none = c' none)
    (a : ∀ v, hue x c v ≤ hue y c' (l.φ v)) : relates x y := by
  obtain ⟨φ,i,p⟩ := get_map (l := l) a
  obtain ⟨M,e⟩ := lift l i p k
  apply M.related
  intro v
  have b := a (some v)
  rw [p] at b
  rw [e,Ties.aim,p]
  exact adjust_order _ _ b

def portrait (x : LargeCore p) (m : Mosaic x.graph) (c : Option x.index → Spin) :=
  m.tint c (hue x c) .root

theorem restore {m : Mosaic x.graph} {n : Mosaic y.graph}
    (k : c none = c' none) (a : Paint.linear (portrait x m c) (portrait y n c')) :
    relates x y := by
  obtain ⟨l,b⟩ := Mosaic.detect a
  exact related l k b

#print axioms restore

end Restored

end
end SCG.GMT
