import SCGLoomPort
import SCGTraceCut

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {U R : Type} {B : Loom U R} {j' : U} {r' : R} {f : A.Pt → B.Pt}
theorem inside (A : Loom I L) {q u : Dart A.Pt} (p : q ∈ A.seam.run l)
    (e : u.1 = q.1) (ne : u ≠ q) : (A.graph.mate u).1 ∈ Set.range (A.cell (A.src l)) := by
  rcases A.board.fabric.cases_dart u with ⟨i,x,k,rfl⟩|⟨s,rfl⟩
  · have eq : i = A.src l := (congrArg Sigma.fst e).trans (A.seam.first p).1
    rw [(A.view i).follow _ k,← eq]
    exact ⟨_,rfl⟩
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp p
  exact (ne (Prod.ext e rfl)).elim

theorem Pinned.arc (h : A.Pinned B f (A.src l) (B.src r')) (e : B.port r' = A.port l)
    (g : Routing A.graph B.graph f) {p : Dart A.Pt} (m : p ∈ A.seam.run l) :
    g.arc (liftDart f p) p := by
  have z : liftDart f p ∈ B.seam.run r' := (h.runs e).subset ⟨p,m,rfl⟩
  refine g.forces (A.full.used _) rfl ?_
  intro u eq ne
  have w := B.inside z eq ne
  rw [← h.range_eq] at w
  obtain ⟨x,t⟩ := w
  refine ⟨_,t.symm,fun a => A.toAxis.apart l ?_⟩
  exact (A.seam.first m).2.symm.trans (congrArg Sigma.fst a)

theorem Pinned.trace [Fintype I] [Fintype U]
    (h : A.Pinned B f (A.src l) (B.src r')) (e : B.port r' = A.port l)
    (g : Routing A.graph B.graph f) : Set.MapsTo f (A.seam.branch l) (B.seam.branch r') := by
  letI : Nonempty I := ⟨A.src l⟩
  have n : (A.seam.branch l)ᶜ.Nonempty :=
    ⟨A.cell (A.src l) ((A.stamp _).free 0),A.self l⟩
  have sub : f ⁻¹' (B.seam.branch r')ᶜ ⊆ (A.seam.branch l)ᶜ := by
    apply g.trace_cut A.linked n
    · intro p d
      have m := (A.seam.member _).mpr d
      have t : liftDart f p ∈ B.seam.run r' := (h.runs e).subset ⟨p,m,rfl⟩
      exact ⟨_,(B.seam.member _).mp t,h.arc e g m⟩
    intro q d
    obtain ⟨p,m,rfl⟩ := (h.runs e).symm.subset ((B.seam.member _).mpr d)
    exact ⟨_,(A.seam.member _).mp m,h.arc e g m⟩
  exact fun _ m => by_contradiction fun p => sub p m

#print axioms Pinned.trace

end Loom

end
end SCG.Graph
