import GM.VertexDiscs

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}
namespace Sketch
variable {f : Sketch G}
variable {D : f.Discs}

def Cut.flip (c : Cut D (G.mate d)) : Cut D d where
  J := c.J
  s := c.t
  t := c.s
  sub := by rw [← f.rev d]; exact c.sub
  arc := c.arc.symm
  fst := by simpa only [G.flip_flip] using c.snd
  snd := c.fst
  left := by simpa only [G.flip_flip] using c.right
  right := c.left

omit [Fintype V] in
theorem Cut.avoid (c : Cut D d) (v) : f.pt v ∉ c.J := by
  intro h
  rcases f.avoid (c.sub h) with rfl|rfl
  · have l := mem_singleton_iff.mp (c.left.subset ⟨h,interior_subset (D.mem _)⟩)
    exact c.fst.2 (l ▸ D.mem _)
  have l := mem_singleton_iff.mp (c.right.subset ⟨h,interior_subset (D.mem _)⟩)
  exact c.snd.2 (l ▸ D.mem _)

omit [Fintype V] in
theorem Cut.hit (c : Cut D d) (a : Cut D e) (x : u ∈ c.J) (y : u ∈ a.J) :
    d = e ∨ d = G.mate e := by
  rcases f.meet (c.sub x) (a.sub y) with l|l|⟨v,rfl⟩
  · exact Or.inl l
  · exact Or.inr l
  exact (c.avoid v x).elim

theorem cuts (D : f.Discs) (g : Sound G) :
    ∃ C : ∀ d, Cut D d, ∀ d, (C (G.mate d)).J = (C d).J ∧ (C (G.mate d)).s = (C d).t := by
  let n := Fintype.equivFin (Dart V)
  let first (d : Dart V) := n d < n (G.mate d)
  have rev : ∀ d, first (G.mate d) ↔ ¬first d := by
    intro d
    unfold first
    rw [G.flip_flip,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (n.injective.ne (g.full.used d)))
  let a (d) := (cut D g d).some
  let C (d) := if first d then a d else (a (G.mate d)).flip
  refine ⟨C,fun d => ?_⟩
  by_cases h : first d
  · simp only [C,ite_eq_left h,ite_eq_right (mt (rev d).mp (not_not.mpr h)),Cut.flip]
    exact ⟨congrArg (fun e => (a e).J) (G.flip d), congrArg (fun e => (a e).t) (G.flip d)⟩
  simp only [C, ite_eq_right h, ite_eq_left ((rev d).mpr h), Cut.flip,and_self]

#print axioms cuts

end Sketch

end Cubic

end
end SCG.GMT
