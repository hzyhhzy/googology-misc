import SCGSurround

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {I L X Y : Type} {d : Axis I L} {π : W → I} {i : I}
  {k r : ℕ} {s : Set W} {a : X → V} [Fintype V] [Fintype W] [Fintype X]

/-- The list of original vertices cannot be partitioned into two
large classes by a cut of size at most k. -/
def Tight (G : Graph V) (k r : ℕ) (a : X → V) :=
  ∀ s, G.width s ≤ k → mass (a ⁻¹' s) ≤ r ∨ mass (a ⁻¹' s)ᶜ ≤ r

theorem Tight.top (b : Tight G k r a) (h : Routing G H f) : Tight H k r (f ∘ a) :=
  fun s l => b _ ((h.width_le s).trans l)

theorem Tight.weaken {n m : ℕ} (b : Tight G k r a) (u : n ≤ k) (v : r ≤ m) :
    Tight G n m a :=
  fun s h => (b s (h.trans u)).imp (fun x => x.trans v) (fun x => x.trans v)

def Faces (H : Graph W) (d : Axis I L) (π : W → I) (i : I)
    (k r : ℕ) (b : X → W) :=
  ∀ l, i ∉ d.side l → H.width (zone d π l) ≤ k → mass (b ⁻¹' zone d π l) ≤ r

theorem Tight.sink [Fintype I] [Nonempty I] {b : X → W} (h : Tight H k r b)
    (n : 2*r < Fintype.card X) (d : Axis I L) (π : W → I) :
    ∃ i, Faces H d π i k r b := by
  let P := fun l => mass ((b ⁻¹' zone d π l)ᶜ) ≤ r
  have pair (l u : L) (x : P l) (y : P u) : ∃ i, i ∈ d.side l ∧ i ∈ d.side u := by
    obtain ⟨v,g,t⟩ := mass.pair n x y
    exact ⟨π (b v),g,t⟩
  obtain ⟨i,u⟩ := d.helly P pair
  refine ⟨i,?_⟩
  intro l no w
  by_contra bad
  have t := h _ (show H.width (zone d π (d.rev l)) ≤ k by rwa [zone_flip,width_compl])
  rw [zone_flip,Set.preimage_compl,compl_compl] at t
  exact no (u l (t.resolve_right bad))

theorem Faces.pin {R : Y → Y → Prop} (h : Faces H d π i k r (f ∘ a))
    (u : Around H d π i k s) (g : Routing G H f) (m : Minor R G.Adj)
    (v : ∀ j, r < mass (a ⁻¹' m.part j)) (j : Y) :
    Meets ((m.comp g.contract).part j) s := by
  apply u.meet ((m.comp g.contract).connected j)
  intro l x t c
  have e : a ⁻¹' m.part j ⊆ (f ∘ a) ⁻¹' zone d π l :=
    fun _ z => c (g.covers z)
  exact not_lt.mpr ((mass.mono e).trans (h l x t)) (v j)

theorem Faces.grid {n : ℕ} (h : Faces H d π i k r (f ∘ a))
    (u : Around H d π i k s) (e : H.Enclosure s k) (g : Routing G H f)
    (m : Minor (Grid (n := n)) G.Adj) (v : ∀ j, r < mass (a ⁻¹' m.part j))
    (outside : ∀ j, ∃ w ∈ m.part j, f w ∉ s) : n ≤ 3*k := by
  apply e.grid (m.comp g.contract) (h.pin u g m v)
  intro j
  obtain ⟨w,p,q⟩ := outside j
  exact ⟨f w,g.covers p,q⟩

theorem Faces.clique [Fintype Y] (h : Faces H d π i k r (f ∘ a))
    (u : Around H d π i k s) (e : H.Enclosure s k) (g : Routing G H f)
    (m : Minor (Clique Y) G.Adj) (v : ∀ j, r < mass (a ⁻¹' m.part j)) :
    Fintype.card Y ≤ 3*k + 5 :=
  e.clique (m.comp g.contract) (h.pin u g m v)

#print axioms Faces.grid
#print axioms Faces.clique
#print axioms Tight.sink

end
end SCG.Graph
