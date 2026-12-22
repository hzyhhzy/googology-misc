import SCGMass
import SCGHelly
import SCGDiscClique

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable [Fintype V] [Fintype W] {I L : Type} {s t : Set V} {k : ℕ}

def hits (m : Minor (Clique W) G.Adj) (s : Set V) : Set W :=
  {i | Meets (m.part i) s}

omit [Fintype V] [Fintype W] in
theorem hit_exit (m : Minor (Clique W) G.Adj) {i j : W}
    (h : i ∈ hits m s) (no : j ∉ hits m s) : ∃ p, G.Out s p ∧ p.1 ∈ m.part i := by
  obtain ⟨u,a,b⟩ := h
  have n : i ≠ j := fun e => no (e ▸ (show i ∈ hits m s from ⟨u,a,b⟩))
  obtain ⟨v,hv,w,hw,k,e⟩ := m.edge_of_ne n n
  by_cases z : v ∈ s
  · exact ⟨(v,k),⟨z,fun q => no ⟨_,hw,e ▸ q⟩⟩,hv⟩
  obtain ⟨x,hx,y,_,⟨l,t⟩,p,q⟩ := (m.connected i).across (P := (· ∈ s)) a hv b z
  exact ⟨(x,l),⟨p,by rwa [t]⟩,hx⟩

theorem hit_bound (m : Minor (Clique W) G.Adj) {j : W}
    (no : j ∉ hits m s) : mass (hits m s) ≤ G.width s := by
  let U := hits m s
  have e (i : U) : ∃ p : ↥(G.rim s), p.val.1 ∈ m.part i := by
    obtain ⟨p,z,h⟩ := hit_exit m i.property no
    exact ⟨⟨p,mem_rim.mpr z⟩,h⟩
  choose f hf using e
  have inj : Function.Injective f := by
    intro i y eq
    have b := hf i
    rw [eq] at b
    exact Subtype.ext (m.apart b (hf y))
  have b := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,mass.subtype] at b

theorem cut_orientation (m : Minor (Clique W) G.Adj) (big : 2*G.width s < Fintype.card W) :
    (∀ i, i ∈ hits m s) ∨ (∀ i, i ∈ hits m sᶜ) := by
  by_contra! no
  obtain ⟨⟨i,h⟩,⟨j,g⟩⟩ := no
  have l := hit_bound m h
  have r := hit_bound m g
  rw [width_compl] at r
  have eq : (hits m s)ᶜ ⊆ hits m sᶜ := by
    intro v a
    obtain ⟨w,u⟩ := (m.connected v).some
    exact ⟨w,u,fun t => a ⟨_,u,t⟩⟩
  have := mass.mono eq
  have := mass.compl (hits m s)
  omega

def zone (d : Axis I L) (f : V → I) (l : L) := f ⁻¹' d.side l

omit [Fintype V] in
@[simp] theorem zone_flip (d : Axis I L) (f : V → I) (l : L) :
    zone d f (d.rev l) = (zone d f l)ᶜ := by ext v; exact d.flip l _

theorem clique_sink [Fintype I] [Nonempty I] (d : Axis I L) (f : V → I)
    (m : Minor (Clique W) G.Adj) (big : 2*k < Fintype.card W) :
    ∃ i, ∀ l, i ∉ d.side l → G.width (zone d f l) ≤ k → ∀ j, ¬m.part j ⊆ zone d f l := by
  let P := fun l => G.width (zone d f l) ≤ k ∧ ∃ i, m.part i ⊆ zone d f l
  have pair (l r : L) (u : P l) (v : P r) : ∃ i, i ∈ d.side l ∧ i ∈ d.side r := by
    obtain ⟨a,i,x⟩ := u
    obtain ⟨_,j,y⟩ := v
    have h := cut_orientation m (s := zone d f l) (by omega)
    rcases h with h|h
    · obtain ⟨w,e,g⟩ := h j
      exact ⟨f w,g,y e⟩
    obtain ⟨w,e,g⟩ := h i
    exact (g (x e)).elim
  obtain ⟨i,u⟩ := d.helly P pair
  exact ⟨i,fun l w b j t => w (u l ⟨b,_,t⟩)⟩

#print axioms clique_sink

end
end SCG.Graph
