import SCGSeatCut

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {s Q : Set V} {v w : V}

def DoubleOut (G : Graph V) (s : Set V) (v : V) :=
  ∃ i j : Slot, i ≠ j ∧ G.Out s (v,i) ∧ G.Out s (v,j)

theorem DoubleOut.of_one (a : v ∈ s)
    (h : ∀ i j, (G.mate (v,i)).1 ∈ s → (G.mate (v,j)).1 ∈ s → i = j) :
    G.DoubleOut s v := by
  by_cases m : (G.mate (v,0)).1 ∈ s
  · exact ⟨1,2,by decide,⟨a,fun u => (by decide : (0:Slot) ≠ 1) (h _ _ m u)⟩,
      ⟨a,fun u => (by decide : (0:Slot) ≠ 2) (h _ _ m u)⟩⟩
  by_cases n : (G.mate (v,1)).1 ∈ s
  · exact ⟨0,2,by decide,⟨a,m⟩,⟨a,fun u => (by decide : (1:Slot) ≠ 2) (h _ _ n u)⟩⟩
  exact ⟨0,1,by decide,⟨a,m⟩,⟨a,n⟩⟩

theorem DoubleOut.two [Fintype V] (p : G.DoubleOut s v) (q : G.DoubleOut s w)
    (u : v ≠ w) : 4 ≤ G.width s := by
  obtain ⟨a,b,m,x,y⟩ := p
  obtain ⟨c,d,n,z,t⟩ := q
  exact four_edges x y z t (by simp [m]) (by simp [u]) (by simp [u])
    (by simp [u]) (by simp [u]) (by simp [n])

theorem DoubleOut.more [Fintype V] (p : G.DoubleOut s v) {x y : Dart V}
    (a : G.Out s x) (b : G.Out s y) (t : x.1 ≠ v) (u : y.1 ≠ v) (l : x.1 ≠ y.1) :
    4 ≤ G.width s := by
  obtain ⟨i,j,m,h,k⟩ := p
  exact four_edges a b h k (fun e => l (congrArg Prod.fst e))
    (fun e => t (congrArg Prod.fst e)) (fun e => t (congrArg Prod.fst e))
    (fun e => u (congrArg Prod.fst e)) (fun e => u (congrArg Prod.fst e)) (by simp [m])

/-- Outside Q the vertices are matched in pairs, each with two distinct
old neighbors. No old vertex has two edges to the new vertices. -/
structure Fringe (G : Graph V) (Q : Set V) : Prop where
  full : G.Full
  old : ∀ v ∈ Q, ∀ i j, (G.mate (v,i)).1 ∉ Q → (G.mate (v,j)).1 ∉ Q → i = j
  inc : ∀ v ∉ Q, (G.mate (v,0)).1 ∈ Q ∧ (G.mate (v,1)).1 ∈ Q ∧
    (G.mate (v,0)).1 ≠ (G.mate (v,1)).1 ∧ (G.mate (v,2)).1 ∉ Q

namespace Fringe
variable (h : G.Fringe Q)

include h
theorem incident (p : (s ∩ Q).Subsingleton) (l : v ∈ s) (k : v ∉ Q) :
    ∃ i, i ≠ (2:Slot) ∧ G.Out s (v,i) := by
  obtain ⟨a,b,t,_⟩ := h.inc v k
  by_cases x : (G.mate (v,0)).1 ∈ s
  · exact ⟨1,by decide,l,fun y => t (p ⟨x,a⟩ ⟨y,b⟩)⟩
  exact ⟨0,by decide,l,x⟩

theorem old_two (p : (s ∩ Q).Subsingleton) (l : v ∈ s) (k : v ∈ Q) :
    G.DoubleOut s v := by
  refine DoubleOut.of_one l ?_
  intro i j a b
  exact h.old v k i j (fun g => h.full _ (p ⟨a,g⟩ ⟨l,k⟩))
    (fun g => h.full _ (p ⟨b,g⟩ ⟨l,k⟩))

theorem small [Fintype V] (p : (s ∩ Q).Subsingleton) (k : G.width s ≤ 3) :
    s.Subsingleton := by
  by_cases e : ∃ v ∈ s, v ∈ Q
  · obtain ⟨v,a,b⟩ := e
    have x := h.old_two p a b
    have all (w) (u : w ∈ s) : w = v := by
      by_cases m : w ∈ Q
      · exact p ⟨u,m⟩ ⟨a,b⟩
      have ne : w ≠ v := fun e => m (e.symm ▸ b)
      obtain ⟨i,ni,t⟩ := h.incident p u m
      let z := (G.mate (w,2)).1
      by_cases d : z ∈ s
      · have nz : z ∉ Q := (h.inc w m).2.2.2
        obtain ⟨j,_,r⟩ := h.incident p d nz
        have nv : z ≠ v := fun e => nz (e.symm ▸ b)
        have nw : w ≠ z := (h.full (w,2)).symm
        have := x.more t r ne nv nw
        omega
      have := x.two (w := w) ⟨i,2,ni,t,⟨u,d⟩⟩ ne.symm
      omega
    exact fun _ a _ b => (all _ a).trans (all _ b).symm
  have two (v) (a : v ∈ s) : G.DoubleOut s v := by
    obtain ⟨w,z,_⟩ := h.inc v (fun x => e ⟨_,a,x⟩)
    exact ⟨0,1,by decide,⟨a,fun y => e ⟨_,y,w⟩⟩,⟨a,fun y => e ⟨_,y,z⟩⟩⟩
  exact fun _ a _ b => by_contradiction fun n => not_le.mpr (by omega : G.width s < 4)
    ((two _ a).two (two _ b) n)

#print axioms small
end Fringe

end
end SCG.Graph
