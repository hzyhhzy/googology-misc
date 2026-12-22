import SCGDiscCross

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
/-- The six branch sets and nine connections of a complete bipartite
minor of order three on each side, entirely in the selected region. -/
structure Patch (G : Graph V) (s : Set V) where
  L : Slot → Set V
  R : Slot → Set V
  left : ∀ i, Joined G.Adj (L i)
  right : ∀ j, Joined G.Adj (R j)
  ll : ∀ {v i k}, v ∈ L i → v ∈ L k → i = k
  rr : ∀ {v j l}, v ∈ R j → v ∈ R l → j = l
  lr : ∀ {v i j}, v ∈ L i → v ∈ R j → False
  hereL : ∀ i, L i ⊆ s
  hereR : ∀ j, R j ⊆ s
  chord : Slot → Slot → Dart V
  src : ∀ i j, (chord i j).1 ∈ L i
  dst : ∀ i j, (G.mate (chord i j)).1 ∈ R j

namespace Patch
variable {i j k l : Slot} (m : G.Patch s)

theorem chord_out (i j : Slot) : G.Out (m.L i) (m.chord i j) :=
  ⟨m.src i j,fun e => m.lr e (m.dst i j)⟩

theorem distinct (i : Slot) (h : j ≠ k) : m.chord i j ≠ m.chord i k := by
  intro e
  have a := m.dst i j
  rw [e] at a
  exact h (m.rr a (m.dst i k))

def a (i : Slot) := (m.left i).some.choose
def b (j : Slot) := (m.right j).some.choose

theorem pathL (i j : Slot) :
    ∃ z, G.Signal (m.L i) (m.a i) (m.chord i j).1 z :=
  connect (m.left i) (m.left i).some.choose_spec (m.src _ _)

theorem pathR (i j : Slot) :
    ∃ z, G.Signal (m.R j) (G.mate (m.chord i j)).1 (m.b j) z :=
  connect (m.right j) (m.dst _ _) (m.right j).some.choose_spec

def strand (i j : Slot) :=
  ((m.pathL i j).choose + G.wireBit (m.chord i j)) + (m.pathR i j).choose

theorem signal (i j : Slot) :
    G.Signal (m.L i ∪ m.R j) (m.a i) (m.b j) (m.strand i j) := by
  have lift {U T : Set V} {x : Dart V → Bit} {u v} (h : G.Signal U u v x) (l : U ⊆ T) :
      G.Signal T u v x :=
    ⟨h.symm,fun _ no => h.inside _ (fun m => no (l m)),h.ends⟩
  have mid : G.Signal (m.L i ∪ m.R j) (m.chord i j).1 (G.mate (m.chord i j)).1
      (G.wireBit (m.chord i j)) := by
    refine ⟨G.wire_sym _,?_,G.charge_wire _⟩
    intro p e
    apply wire_off
    · rintro rfl; exact e (Or.inl (m.src _ _))
    rintro rfl; exact e (Or.inr (m.dst _ _))
  exact ((lift (m.pathL i j).choose_spec Set.subset_union_left).trans mid).trans
    (lift (m.pathR i j).choose_spec Set.subset_union_right)

theorem away (i j : Slot) (hu : u ∉ m.L i) (hv : u ∉ m.R j) (c : Slot) :
    m.strand i j (u,c) = 0 := (m.signal i j).inside _ (fun e => e.elim hu hv)

theorem limit (h : G.Out (m.L i) q) (j : Slot) :
    m.strand i j q = pulse (m.chord i j) q := by
  have x := (m.pathL i j).choose_spec.out (Set.Subset.refl _) h
  have y := (m.pathR i j).choose_spec.inside q (fun e => m.lr h.1 e)
  rw [strand,Pi.add_apply,Pi.add_apply,x,y,zero_add,add_zero,wire_out (m.chord_out i j) h.1]

def circuit (i j : Slot) :=
  m.strand 0 0 + m.strand 0 j + (m.strand i 0 + m.strand i j)

theorem circuit_even (i j : Slot) : G.Balanced s (m.circuit i j) := by
  refine ⟨((m.signal _ _).symm.add (m.signal _ _).symm).add
    ((m.signal _ _).symm.add (m.signal _ _).symm),?_⟩
  intro z _
  rw [circuit,charge_add,charge_add,charge_add,(m.signal _ _).ends,
    (m.signal _ _).ends,(m.signal _ _).ends,(m.signal _ _).ends,
    add_add_add_comm (pulse (m.a 0) z),twice,zero_add,
    add_add_add_comm (pulse (m.a i) z),twice,zero_add,twice]

theorem quiet (i j : Slot) (n : v ∉ m.L 0) (u : v ∉ m.R 0)
    (p : v ∉ m.L i) (q : v ∉ m.R j) (c : Slot) : m.circuit i j (v,c) = 0 := by
  simp [circuit,m.away 0 0 n u c,m.away 0 j n q c,m.away i 0 p u c,m.away i j p q c]

theorem on_left (h : v ∈ m.L 0) (a : i ≠ 0) (b : k ≠ 0) (j : Slot) :
    LocEq (m.circuit i j) (m.circuit k j) v := by
  intro c
  have off (r : Slot) (u : r ≠ 0) (t : Slot) := m.away r t (u := v)
    (fun w => u (m.ll w h)) (m.lr h) c
  simp [circuit,off _ a,off _ b]

theorem on_right (h : v ∈ m.R 0) (a : j ≠ 0) (b : l ≠ 0) (i : Slot) :
    LocEq (m.circuit i j) (m.circuit i l) v := by
  intro c
  have off (r : Slot) (u : r ≠ 0) (t : Slot) := m.away t r (u := v)
    (fun w => m.lr w h) (fun w => u (m.rr w h)) c
  simp [circuit,off _ a,off _ b]

#print axioms circuit_even
end Patch

end
end SCG.Graph
