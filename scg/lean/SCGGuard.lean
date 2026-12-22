import SCGNetLift

/-! Local tests that force the first edge of a topological path or its
branch vertex. Only the images of vertices have to be identified. -/
namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {p r : Dart V} {q u : Dart W} {v : V} {w : W}

namespace Routing

theorem starts (a : Routing G H f) (h : a.arc q p) (e : q.1 = f v) : p.1 = v := by
  have k : q = (f v,q.2) := Prod.ext e rfl
  exact ((a.branch v p).mp ⟨q.2,by rwa [← k]⟩).1

theorem forces (a : Routing G H f) (hp : G.Used p) (eq : f p.1 = q.1)
    (block : ∀ u : Dart W, u.1 = q.1 → u ≠ q →
      ∃ z, (H.mate u).1 = f z ∧ (G.mate p).1 ≠ z) : a.arc q p := by
  obtain ⟨i,h⟩ := (a.branch p.1 p).mpr ⟨rfl,hp⟩
  by_cases e : (f p.1,i) = q
  · rwa [e] at h
  obtain ⟨z,m,n⟩ := block (f p.1,i) eq e
  exact (n (a.starts (a.reverse h) m)).elim

theorem joint (a : Routing G H f) (reg : G.Full) {i j : Slot}
    (x : a.arc (w,i) p) (y : a.arc (w,j) r) (ne : p ≠ r) (same : p.1 = r.1) :
    f p.1 = w := by
  by_cases h : w ∈ Set.range f
  · obtain ⟨z,rfl⟩ := h
    exact congrArg f (a.starts x rfl)
  obtain ⟨k,t⟩ := a.turn h x
  obtain ⟨l,u⟩ := a.turn h y
  have ik : i ≠ k := by
    rintro rfl
    exact reg.used p (a.unique t x)
  have il : i ≠ l := by
    rintro rfl
    exact reg r ((congrArg Prod.fst (a.unique u x)).trans same)
  have jk : j ≠ k := by
    rintro rfl
    exact reg p ((congrArg Prod.fst (a.unique t y)).trans same.symm)
  have jl : j ≠ l := by
    rintro rfl
    exact reg.used r (a.unique u y)
  have kl : k ≠ l := by
    rintro rfl
    exact ne (G.flip.injective (a.unique t u))
  obtain rfl := collide _ _ _ _ il jk ik jl kl
  exact (ne (a.unique x y)).elim

theorem crosses [Fintype W] (a : Routing G H f) {s : Set W}
    (h : H.Out s q) (k : a.arc q p)
    (stop : ∀ u, H.Out s u → ¬a.arc u (G.mate p)) :
    G.Out (f ⁻¹' s) p := by
  have pos : 0 < (a.across s p).card := card_pos.mpr ⟨q,mem_across.mpr ⟨h,k⟩⟩
  have zero : (a.across s (G.mate p)).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro u hu
    exact stop u (mem_across.mp hu).1 (mem_across.mp hu).2
  have t := a.flux s p
  rw [zero] at t
  change f p.1 ∈ s ∧ f (G.mate p).1 ∉ s
  have h1 : 0 < bit (f p.1 ∈ s) := by
    have hh : 0 ≤ bit (f (G.mate p).1 ∈ s) := by unfold bit; split <;> decide
    omega
  have h2 : bit (f (G.mate p).1 ∈ s) < 1 := by
    have hh : bit (f p.1 ∈ s) ≤ 1 := by unfold bit; split <;> decide
    omega
  constructor
  · exact by_contradiction fun e => (lt_irrefl _) (h1.trans_eq (bit_false e))
  exact fun e => (lt_irrefl _) ((bit_true e).symm.trans_lt h2)

end Routing

theorem only_out [Fintype V] {s : Set V} (h : G.width s ≤ 1)
    (a : G.Out s p) (b : G.Out s r) : p = r :=
  card_le_one_iff.mp h (mem_rim.mpr a) (mem_rim.mpr b)

#print axioms Routing.joint
#print axioms Routing.crosses
end
end SCG.Graph
