import SCGCliqueCut
import SCGDrumClique

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {I L : Type} {d : Axis I L} {π : V → I} {i : I} {k r : ℕ} {s t : Set V}
  [Fintype V] [Fintype W]

/-- Every connected set avoiding s lies in a single exterior branch
of width at most k, facing away from the chosen tree vertex. -/
def Around (G : Graph V) (d : Axis I L) (π : V → I) (i : I) (k : ℕ) (s : Set V) : Prop :=
  ∀ u, Joined G.Adj u → u ⊆ sᶜ →
    ∃ l, i ∉ d.side l ∧ G.width (zone d π l) ≤ k ∧ u ⊆ zone d π l

theorem Around.meet (h : Around G d π i k s) (c : Joined G.Adj t)
    (a : ∀ l, i ∉ d.side l → G.width (zone d π l) ≤ k → ¬t ⊆ zone d π l) :
    Meets t s := by
  by_contra bad
  obtain ⟨l,p,q,u⟩ := h t c (fun v m n => bad ⟨_,m,n⟩)
  exact a l p q u

theorem hits_mass (m : Minor (Clique W) G.Adj) (s : Set V) : mass (hits m s) ≤ mass s := by
  let U := hits m s
  have a (i : U) : ∃ v, v ∈ m.part i ∧ v ∈ s := i.property
  choose f hx hy using a
  have inj : Function.Injective f := by
    intro i j e
    have x := hx i
    rw [e] at x
    exact Subtype.ext (m.apart x (hx j))
  exact (mass.subtype U).symm.le.trans (mass.lift f inj hy)

theorem Enclosure.hits_le (e : G.Enclosure s k) (m : Minor (Clique W) G.Adj) :
    mass (hits m s) ≤ 3*k + 5 := by
  rw [← mass.subtype]
  exact e.clique (restrictClique m ((↑) : ↥(hits m s) → W) Subtype.val_injective)
    (fun i => i.property)

theorem Enclosure.loss (e : G.Enclosure s k) (m : Minor (Clique W) G.Adj)
    (v : ∀ j, Meets (m.part j) t) :
    Fintype.card W ≤ 3*k + 5 + mass (t \ s) := by
  have sub : (hits m s)ᶜ ⊆ hits m (t \ s) := by
    intro j n
    obtain ⟨x,p,q⟩ := v j
    exact ⟨_,p,q,fun a => n ⟨_,p,a⟩⟩
  rw [← mass.compl (hits m s)]
  exact Nat.add_le_add (e.hits_le m) ((mass.mono sub).trans (hits_mass m _))

/-- The set t may additionally contain a bounded number of nonplanar
chord endpoints. The internal complexity of each attached arm is free. -/
def Mosaic (G : Graph V) (d : Axis I L) (π : V → I) (k r : ℕ) : Prop :=
  ∀ i, ∃ s t, Around G d π i k t ∧ Nonempty (G.Enclosure s k) ∧ mass (t \ s) ≤ r

namespace Mosaic
variable [Fintype I] [Nonempty I]

theorem bound (h : Mosaic G d π k r) (m : Minor (Clique W) G.Adj) :
    Fintype.card W ≤ 3*k + 5 + r := by
  by_cases b : 2*k < Fintype.card W
  · obtain ⟨i,p⟩ := clique_sink d π m b
    obtain ⟨s,t,a,⟨e⟩,loss⟩ := h i
    exact (e.loss m (fun j => a.meet (m.connected j) (fun l x y => p l x y j))).trans
      (Nat.add_le_add_left loss _)
  omega

theorem exclude (h : Mosaic G d π k r) {A : Type} (D : Drum.Palette A) (a : A)
    (big : 3*k + 5 + r < D.M) : ¬(D.control a).Top G := by
  intro g
  obtain ⟨m⟩ := D.clash a g
  have z := h.bound m
  rw [Fintype.card_fin] at z
  exact not_le.mpr big z

#print axioms exclude
end Mosaic

end
end SCG.Graph
