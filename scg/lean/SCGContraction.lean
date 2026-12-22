import SCGCellCyclic
import SCGSplice

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable [Fintype V] {σ : V → I} {i j : I}

structure Contraction (G : Graph V) [Fintype V] (σ : V → I) where
  cells : G.Cells σ
  num : ∀ i, G.Number (areaOf σ i)
  width : ∀ i, G.width (areaOf σ i) = 3

namespace Contraction
variable (C : G.Contraction σ)

theorem get (v : Dart I) : ∃ p, G.Out (areaOf σ v.1) p ∧
    (C.num v.1).port (G.line p) = v.2.val := by
  obtain ⟨e,⟨p,d,rfl⟩,u⟩ := (C.num v.1).cover v.2.val (by rw [C.width]; exact v.2.isLt)
  exact ⟨p,d,u⟩

def put (v : Dart I) := (C.get v).choose

theorem out (v : Dart I) : G.Out (areaOf σ v.1) (C.put v) := (C.get v).choose_spec.1

theorem label (v : Dart I) : (C.num v.1).port (G.line (C.put v)) = v.2.val :=
  (C.get v).choose_spec.2

theorem start (v : Dart I) : σ (C.put v).1 = v.1 := (C.out v).1

theorem inj : Function.Injective C.put := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  obtain rfl : i = j := (C.start _).symm.trans
    ((congrArg (fun p => σ p.1) h).trans (C.start _))
  have r := C.label (i,b)
  rw [h] at r
  exact Prod.ext rfl (Fin.ext (r.symm.trans (C.label (i,d))))

theorem named (a : G.Out (areaOf σ i) p) :
    ∃ d : Slot, C.put (i,d) = p := by
  let d : Slot := ⟨(C.num i).port (G.line p),by rw [← C.width i];exact (C.num i).lt a.in_border⟩
  have h := C.out (i,d)
  exact ⟨d,h.unique a ((C.num i).inj h.in_border a.in_border (C.label (i,d)))⟩

theorem turn (v : Dart I) : ∃ w, C.put w = G.mate (C.put v) := by
  have h : G.Out (areaOf σ (σ (G.mate (C.put v)).1)) (G.mate (C.put v)) := by
    refine ⟨rfl,?_⟩
    rw [G.flip]
    intro e
    exact (C.out v).2 (Eq.trans (Eq.symm e) (C.start v))
  obtain ⟨d,k⟩ := C.named h
  exact ⟨_,k⟩

def graph : Graph I where
  mate v := (C.turn v).choose
  flip v := C.inj (by
    rw [(C.turn _).choose_spec,(C.turn _).choose_spec,G.flip])

theorem flip (v : Dart I) : G.mate (C.put v) = C.put (C.graph.mate v) :=
  (C.turn v).choose_spec.symm

theorem full : C.graph.Full := by
  intro v e
  apply (C.out v).2
  rw [C.flip]
  exact (C.start _).trans e

def expand : Torso.Expansion G C.graph σ where
  put := C.put
  inj := C.inj
  start := C.start
  flip := C.flip
  cover := by
    intro p d
    obtain ⟨i,g⟩ := C.named (i := σ p.1) (p := p) ⟨rfl,d⟩
    exact ⟨_,g⟩

def contract : Minor C.graph.Adj G.Adj where
  part := areaOf σ
  connected i := (C.cells.unit i).1
  apart := fun h k => Eq.trans (Eq.symm h) k
  edge := by
    rintro i j ⟨u,rfl⟩
    let p := C.put (i,u)
    have h : σ (G.mate p).1 = (C.graph.mate (i,u)).1 := by
      unfold p
      rw [C.flip,C.start]
    exact ⟨p.1,C.start (i,u),_,h,Or.inr ⟨p.2,rfl⟩⟩

#print axioms contract
end Contraction

end
end SCG.Graph
