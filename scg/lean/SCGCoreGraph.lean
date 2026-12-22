import SCGCoreBound
import SCGCubicCore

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

namespace LargeCore
variable {p : ℕ} (x : LargeCore p)

abbrev origin := Fin x.parent.host.n
abbrev host := x.parent.host.graph
abbrev cap := capTag x.parent.side x.plan.tag

def numbering (i : Option x.index) : x.host.Number (areaOf x.cap i) where
  port := (x.plan.map.idx i).port
  lt := by
    cases i with
    | none =>
      rw [cap_none,width_compl,border_compl]
      exact x.parent.trace.num.lt
    | some i =>
      rw [cap_some]
      exact (x.plan.sub i).num.lt
  inj := by
    cases i with
    | none =>
      rw [cap_none,border_compl]
      exact x.parent.trace.num.inj
    | some i =>
      rw [cap_some]
      exact (x.plan.sub i).num.inj
  cover := by
    cases i with
    | none =>
      rw [cap_none,width_compl,border_compl]
      exact x.parent.trace.num.cover
    | some i =>
      rw [cap_some]
      exact (x.plan.sub i).num.cover

theorem enough : 5 < Fintype.card (Option x.index) := Division.many x.many

def quotient : x.host.Contraction x.cap where
  cells := x.plan.div.cells
  num := x.numbering
  width := x.plan.div.cells.cubic x.enough

abbrev graph := x.quotient.graph

theorem full : x.graph.Full := x.quotient.full

theorem cyclic : x.graph.Cyclic := x.quotient.cyclic x.enough

theorem linked : x.graph.Linked 3 := x.cyclic.linked x.full

theorem omitK : ¬Nonempty (Minor (Clique (Fin p)) x.graph.Adj) := by
  rintro ⟨m⟩
  exact x.parent.host.omitK ⟨m.comp x.quotient.contract⟩

#print axioms cyclic
#print axioms omitK

end LargeCore

end
end SCG.Upper
