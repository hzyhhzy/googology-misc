import SCGBipart

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
namespace Patch
variable {i j k l : Slot} (m : G.Patch s)

theorem quiet_pair (hl : v ∉ m.L 0) (hr : v ∉ m.R 0) (a : i ≠ k) (b : j ≠ l) :
    Quiet (m.circuit i j) (m.circuit k l) v := by
  by_cases z : v ∈ m.L i
  · exact Or.inr (m.quiet _ _ hl hr (fun e => a (m.ll z e)) (m.lr z))
  by_cases w : v ∈ m.R j
  · exact Or.inr (m.quiet _ _ hl hr (fun e => m.lr e w) (fun e => b (m.rr w e)))
  exact Or.inl (m.quiet _ _ hl hr z w)

theorem test : G.Test s (m.L 0) (m.circuit 1 1) (m.circuit 2 2)
    (m.circuit 1 2) (m.circuit 2 1) := by
  refine ⟨m.circuit_even _ _,m.circuit_even _ _,m.circuit_even _ _,m.circuit_even _ _,?_,?_⟩
  · intro v _ h
    exact ⟨m.on_left h (by decide) (by decide) _,m.on_left h (by decide) (by decide) _⟩
  intro v _ h
  by_cases hr : v ∈ m.R 0
  · exact Or.inl ⟨m.on_right hr (by decide) (by decide) _,m.on_right hr (by decide) (by decide) _⟩
  exact Or.inr ⟨m.quiet_pair h hr (by decide) (by decide),m.quiet_pair h hr (by decide) (by decide)⟩

theorem outside (h : G.Out s q) (i j : Slot) : m.circuit i j q = 0 := by
  rw [← (m.circuit_even i j).symm q]
  have off (u v : Slot) : m.strand u v (G.mate q) = 0 :=
    (m.signal u v).inside _ fun z => h.2 (z.elim (fun e => m.hereL u e) (fun e => m.hereR v e))
  simp [circuit,off]

theorem only (w : G.Out (m.L 0) p) (i j : Slot) (hi : i ≠ 0) :
    m.circuit i j p = pulse (m.chord 0 0) p + pulse (m.chord 0 j) p := by
  have off (r : Slot) : m.strand i r p = 0 :=
    m.away _ _ (fun e => hi (m.ll e w.1)) (m.lr w.1) p.2
  simp [circuit,m.limit w,off]

theorem product (w : G.Out (m.L 0) p) :
    (m.circuit 1 1 * m.circuit 2 2) p = pulse (m.chord 0 0) p := by
  rw [Pi.mul_apply,m.only w 1 1 (by decide),m.only w 2 2 (by decide)]
  by_cases a : p = m.chord 0 0
  · subst p
    simp [pulse_off (m.distinct 0 (show (0:Slot) ≠ 1 by decide)),
      pulse_off (m.distinct 0 (show (0:Slot) ≠ 2 by decide))]
  rw [pulse_off a,zero_add,zero_add]
  by_cases b : p = m.chord 0 1
  · subst p
    rw [pulse_off (m.distinct 0 (show (1:Slot) ≠ 2 by decide)),mul_zero]
  rw [pulse_off b,zero_mul]

variable [Fintype V]

theorem odd (r : G.Full) :
    regionSum s (m.L 0) (m.circuit 1 1 * m.circuit 2 2) = 1 := by
  have eq : ∀ v, v ∈ s ∧ v ∈ m.L 0 ↔ v ∈ m.L 0 :=
    fun v => ⟨And.right,fun e => ⟨m.hereL 0 e,e⟩⟩
  simp only [regionSum,eq]
  rw [parity r ((m.circuit_even 1 1).symm.mul (m.circuit_even 2 2).symm)]
  have a := m.chord_out 0 0
  rw [sum_eq_single_of_mem (m.chord 0 0) (mem_rim.mpr a),m.product a,pulse_self]
  exact fun q h z => (m.product (mem_rim.mp h)).trans (pulse_off z)

include m in
theorem impossible {a : List (Dart V)} (d : G.Disc s a) : False := by
  have h := d.pair _ _ _ _ _ m.test
  have off (i j : Slot) : ∀ p ∈ a, m.circuit i j p = 0 :=
    fun _ z => m.outside ((d.spec _).mp z) _ _
  rw [inter_zero_left (off 1 1),inter_zero_left (off 1 2),zero_add,m.odd d.full] at h
  exact zero_ne_one h

#print axioms impossible

end Patch

end
end SCG.Graph
