import SCGComponentsMap
import SCGCabling
import SCGAtZero

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

open Graph Incidence

structure Connected (p : ℕ) where
  n : ℕ
  graph : Graph (Fin n)
  simple : graph.Simple
  joined : Joined graph.Adj Set.univ
  omitK : ¬Nonempty (Minor (Clique (Fin p)) graph.Adj)

variable {p : ℕ}

def connectedRel (x y : Connected p) : Prop :=
  (x.graph.circuit Set.univ).Fits (y.graph.circuit Set.univ)

def pieces (x : Free p) : Pieces x.val.val.2 :=
  fun i => Piece.make x.val.property (component_closed i)

def onePart (x : Free p) (i : Component x.val.val.2) : Connected p where
  n := (pieces x i).n
  graph := (pieces x i).graph
  simple := (pieces x i).simple
  joined := (pieces x i).joined (component_joined i)
  omitK h := x.property ⟨h.some.comp (pieces x i).into⟩

theorem free_fixed (h : Fixed (allOf single (Connected p)) connectedRel) :
    Fixed (allOf single (Free p)) (excluded p) := by
  let I : Free p → Type := fun x => Component x.val.val.2
  letI : ∀ x, Fintype (I x) := fun _ => Fintype.ofFinite _
  refine h.bag I onePart (fun _ _ _ _ => trivial) ?_
  intro s x y _ _ f inj ok
  have g (i : I x) : Nonempty (Minor (pieces x i).graph.Adj (pieces y (f i)).graph.Adj) := by
    obtain ⟨a,⟨m⟩⟩ := ok i
    exact ⟨Cabling.minor m⟩
  exact ⟨Pieces.assemble (pieces x) (pieces y) f (fun i => (g i).some) inj⟩

theorem of_connected (h : ∀ p : ℕ, Fixed (allOf single (Connected p)) connectedRel) :
    Exact := exact_iff_noK.mpr fun p => (free_fixed (h p)).strict

#print axioms of_connected

end
end SCG.Upper
