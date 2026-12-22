import GM.Spin
import SCGCoreGraph
import SCGCluster
import SCGFan
import SCGDoubleExit

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
/-- Properties of each quotient with more than four children. -/
structure Sound (G : SCG.Graph V) : Prop where
  full : G.Full
  cyclic : G.Cyclic
  size : 5 < Fintype.card V

theorem sound {p} (x : SCG.Upper.LargeCore p) : Sound x.graph := ⟨x.full,x.cyclic,x.enough⟩

theorem Sound.link (g : Sound G) : G.Linked 3 := g.cyclic.linked g.full

theorem Sound.simple (g : Sound G) : G.Simple :=
  g.link.simple_of_large g.full ((by decide : 2 ≤ 5).trans_lt g.size)

abbrev N (G : SCG.Graph V) (v : V) (i : Slot) := (G.mate (v,i)).1

theorem Sound.inj (g : Sound G) (v : V) : Function.Injective (N G v) :=
  fun i j => g.simple.noParallel v i j (g.full.used _) (g.full.used _)

theorem Sound.ne (g : Sound G) (v : V) (i : Slot) : N G v i ≠ v := g.full _

omit [Fintype V] in
theorem adj (G : SCG.Graph V) (v : V) (i : Slot) : G.Adj v (N G v i) := ⟨_,rfl⟩

omit [Fintype V] in
theorem sym (x y : V) (h : G.Adj x y) : G.Adj y x := h.symm

theorem Sound.diff (g : Sound G) (h : G.Adj v x) : v ≠ x := by
  obtain ⟨i,rfl⟩ := h
  exact (g.ne _ i).symm

def simple (g : Sound G) : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ => Adj.symm⟩
  loopless := ⟨fun _ h => g.diff h rfl⟩

/-- Endpoints are recorded by their neighbours. A direct edge has an
empty interior. A nonempty interior is only required to be connected. -/
structure Arm (G : SCG.Graph V) (v r a b : V) (U : Set V) : Prop where
  source : v ∉ U
  target : r ∉ U
  route : (a = r ∧ b = v ∧ U = ∅) ∨ (a ∈ U ∧ b ∈ U ∧ Joined G.Adj U)

structure Link (G : SCG.Graph V) (v r : V) (σ : Spin) (L : Slot → Set V) : Prop where
  each : ∀ i, Arm G v r (N G v i) (N G r (σ i)) (L i)
  sep : Pairwise (fun i j => Disjoint (L i) (L j))

def paths (G : SCG.Graph V) (v r : V) (σ : Spin) := ∃ L, Link G v r σ L

/-- Agreement at one position and disagreement at another suffices
for three ends. -/
def both (G : SCG.Graph V) (v r : V) : Prop :=
  ∃ σ τ, paths G v r σ ∧ paths G v r τ ∧ (∃ i, σ i = τ i) ∧ ∃ j, σ j ≠ τ j

omit [Fintype V] in
theorem Arm.first (q : Arm G v r a b U) (n : a ≠ r) : a ∈ U :=
  (q.route.resolve_left (fun c => n c.1)).1

omit [Fintype V] in
theorem Arm.last (q : Arm G v r a b U) (n : b ≠ v) : b ∈ U :=
  (q.route.resolve_left (fun c => n c.2.1)).2.1

omit [Fintype V] in
theorem Arm.join (q : Arm G v r a b U) (h : U.Nonempty) : Joined G.Adj U :=
  (q.route.resolve_left (fun c => h.ne_empty c.2.2)).2.2

#print axioms Sound.simple

end Cubic

end
end SCG.GMT
