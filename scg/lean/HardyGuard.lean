import SCGRelayBound

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open Relay
variable {n : ℕ}

def spare : Tag := (7,true,true)

theorem spare_unused (e : Expr n) : e.colour ≠ some spare := by
  cases e <;> simp [Expr.colour,Expr.kind,baseTag,Relay.tag,spare]

def watch (n : ℕ) := (palette n).control spare

def guard (n : ℕ) := code (watch n)

theorem watch_full (n : ℕ) : (watch n).Full := (palette n).kit.full _
theorem watch_cyclic (n : ℕ) : (watch n).Cyclic := (palette n).kit.cyclic _
theorem watch_separate (n : ℕ) (e : Expr n) : ¬ (watch n).Top ((kit n).part e) := by
  intro h
  have eq := (distinct n).colour (x := .inl spare) (y := e.kind) h
  exact spare_unused e eq.symm

theorem watch_pattern {V : Type} [Fintype V] {G : Graph V} {t : Pattern (Expr n)}
    (b : Pattern.Built (kit n) t G) : ¬ (watch n).Top G := by
  rintro ⟨f,⟨q⟩⟩
  obtain ⟨i,m⟩ := b.chart.locate q (watch_cyclic n)
  exact watch_separate n (t.label i) ⟨_,⟨(b.chart.part i).project q (watch_full n) m⟩⟩

theorem watch_net {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
    [Fintype I] [Fintype L] (d : Net L X) (h : ∀ i, ¬ (watch n).Top (d.part i)) :
    ¬ (watch n).Top d.graph := by
  rintro ⟨f,⟨q⟩⟩
  have reg := watch_full n
  have b := Net.single_part q ((watch_cyclic n).linked reg) reg ((palette n).top spare)
  exact h _ ⟨_,⟨b.model q reg⟩⟩

/-- The chosen assemblies will also be required to satisfy the explicit size bound. -/
structure Builder (n : ℕ) where
  V : Base n → Type
  finite : ∀ x, Fintype (V x)
  graph : ∀ x, Graph (V x)
  built : letI := finite
          ∀ x, Pattern.Built (kit n) (bodyTree x) (graph x)

namespace Builder
variable (B : Builder n)
local instance : ∀ x, Fintype (B.V x) := B.finite

abbrev engine (x : Base n) := Unfolding.Design.net (B := (grammar n).design) B.built x

def encode (x : Slice n) := code (B.engine (unpack x)).graph

set_option maxHeartbeats 600000 in
theorem reflects (x y : Slice n) (h : subcubic (B.encode x) (B.encode y)) :
    x.val.val ≤ y.val.val := by
  exact (Unfolding.Design.reflect (B := (grammar n).design) (x := unpack x) (y := unpack y) (b := B.built) (sound n).reads (thin x) (thin y)
    ((code_iff (B.engine (unpack x)).graph (B.engine (unpack y)).graph).mp h)).2

theorem excludes (x : Slice n) : ¬ subcubic (guard n) (B.encode x) := by
  intro h
  exact watch_net (B.engine (unpack x)) (fun i => watch_pattern (B.built i.1))
    ((code_iff _ _).mp h)

end Builder

theorem control_size {A : Type} (D : Drum.Palette A) (a : A) :
    Fintype.card (D.Space a) = 2 * D.n := by
  simp [Drum.Palette.Space,Drum.Pt,Nat.mul_comm]

theorem guard_card {A : Type} (D : Drum.Palette A) (a : A) :
    (code (D.control a)).1 = 2 * D.n := control_size D a

theorem guard_size (n : ℕ) : (guard n).1 = 2 * (palette n).n :=
  guard_card (palette n) spare

#print axioms Builder.excludes
#print axioms Builder.reflects
#print axioms guard_size

end
end SCG.Hardy
