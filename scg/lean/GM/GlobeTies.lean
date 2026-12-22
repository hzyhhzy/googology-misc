import GM.GlobeBranches
import GM.WholeWires

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w : V} {r : W}
  {i j k : Slot} {σ τ : Spin}
variable {H : SCG.Graph W} {s : V → Spin} {t : W → Spin}
  {d e : Dart V} {u z : Dart W}

open GraphMinor.Surface GraphMinor GraphMinor.GM19
open Paint

namespace Mosaic
variable {m : Mosaic G} {n : Mosaic H} {σv : Globe → Set Globe}
  {σe : Set Globe → Set Globe} {K : Set Globe}
  {Γ Γ' : GM19.Painting Globe} {x y : Globe}

theorem match_port (a : IsInflation (m.slim s) (n.slim t) σv σe)
    (p : σe (m.hub s v) = n.hub t r) (i : Slot) :
    n.port t r i ∈ σv (m.port s v i) := by
  have u := a.ends _ (m.hub_slim s v)
  rw [m.hub_ends,p,n.hub_ends] at u
  rcases slot_cases i with rfl|rfl|rfl
  · exact u 0 (by simp) (by simp)
  · exact u 1 (by simp) (by simp)
  exact u 2 (by simp) (by simp)

theorem inject (a : IsInflation (m.slim s) (n.slim t) σv σe)
    {φ : V → W} (p : ∀ v, σe (m.hub s v) = n.hub t (φ v)) :
    Function.Injective φ := by
  intro v w h
  apply m.hub_inj s
  exact a.edge_injOn (m.hub_slim s _) (m.hub_slim s _) (by rw [p,p,h])

theorem unique (a : IsInflation (m.slim s) (n.slim t) σv σe)
    (h : u ∈ m.branch n σv d) (k : u ∈ m.branch n σv e) : d = e :=
  by_contra fun b => disjoint_left.mp (a.vertex_disjoint _ (m.port_mem s _) _
    (m.port_mem s _) (m.inj.ne b)) h k

variable {Ω : Type} [Preorder Ω] [WellQuasiOrderedLE Ω]
  {q : Ω} {f : V → Ω} {g : W → Ω}

theorem match_hub (a : IsColouredInflation (scheme q) (m.tint s f q)
    (n.tint t g q) σv σe) (v : V) :
    ∃ r, σe (m.hub s v) = n.hub t r ∧ f v ≤ g r := by
  have k := m.hub_slim s v
  have b := m.hub_three s v
  have z : IsInflation (m.slim s) (n.slim t) σv σe := a.isInflation
  obtain ⟨r,h⟩ := n.all_hubs (z.edge_mem _ k) ((z.edge_size _ k).trans b)
  have l := a.le_internal_3 _ k (internal_of_three _ k b) b
  rw [← h,m.tint_hub,n.tint_hub] at l
  exact ⟨r,h.symm,l.1⟩

theorem detect (a : linear (m.tint s f q) (n.tint t g q)) :
    ∃ l : Ties G H s t, ∀ v, f v ≤ g (l.φ v) := by
  obtain ⟨σv,σe,z⟩ := a
  choose φ k b using match_hub z.toIsColouredInflation
  have r : IsInflation (m.slim s) (n.slim t) σv σe := z.isInflation
  let l : Ties G H s t := {
    φ := φ
    inj := inject r k
    piece := m.branch n σv
    conn := tied r
    unique := fun {_ _ _} => unique r
    glue := bridges r
    atPort := fun v i => match_port r (k v) i
  }
  exact ⟨l,b⟩

#print axioms detect

end Mosaic

end Cubic

end
end SCG.GMT
