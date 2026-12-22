import SCGSeamLink

namespace SCG.Graph
noncomputable section
open Cylinder
open scoped Classical
variable {I L : Type} {T : I → Type} {n : I → ℕ}

structure Board (n : I → ℕ) (T : I → Type) where
  panel : ∀ i, Panel (n i) (T i)
  peer : Sigma T → Sigma T
  flip : Function.Involutive peer
  apart : ∀ p, peer p ≠ p

namespace Board
variable [∀ i, Size (n i)] {D : Axis I L} (B : Board n T)

abbrev fabric : Fabric (fun i => Site (n i)) T where
  base i := (quad (n i)).graph
  piece i := (B.panel i).seat
  peer := B.peer
  flip := B.flip
  apart := B.apart

abbrev Pt := B.fabric.Pt
abbrev graph := B.fabric.graph
abbrev cell (i : I) := B.fabric.atV i
abbrev old (i : I) := B.fabric.old i
abbrev tip := B.fabric.tip

theorem view (i : I) : (B.panel i).graph.View B.graph (B.cell i) :=
  B.fabric.view i

theorem mesh (i : I) : Mesh B.graph (B.old i) :=
  Panel.mesh (B.view i)

theorem link (J : Seam B.fabric D) (l : L) {r t : ℕ}
    (x : r < n (D.src l)) (y : t < n (D.src (D.rev l))) :
    Nonempty (B.graph.Cable (B.old (D.src l)) (B.old (D.src (D.rev l))) (J.w l) r t) := by
  obtain ⟨a,b,h⟩ := J.path l
  exact ⟨Panel.cable (B.view _) (B.view _) (B.fabric.disjoint (D.apart l).symm) a b h x y⟩

theorem four (J : Seam B.fabric D) : B.fabric.Four D := by
  intro l
  have e (i : I) : 1 < n i := by have := low (n i); omega
  obtain ⟨q⟩ := B.link J l (e _) (e _)
  exact ⟨q.weaken (J.wide l) le_rfl le_rfl⟩

variable [Fintype I] [∀ i, Fintype (T i)]

theorem tight (i : I) {k : ℕ} (h : k < n i) : B.graph.Tight k (allowance k) (B.old i) :=
  (B.mesh i).tight h

theorem cyclic [Nonempty I] (J : Seam B.fabric D) : B.graph.Cyclic :=
  (B.four J).cyclic (fun i => Cylinder.cyclic (n i))

#print axioms cyclic
#print axioms link
end Board
end
end SCG.Graph
