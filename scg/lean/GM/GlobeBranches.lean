import GM.Ties
import GM.Tint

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

theorem of_preconnected {α : Type} (L : SimpleGraph α) {A : Set α}
    (a : A.Nonempty) (b : (L.induce A).Preconnected) : Joined L.Adj A := by
  refine ⟨a,?_⟩
  intro P step x u p y v
  have h : ∀ z : A, Relation.ReflTransGen (L.induce A).Adj ⟨x,u⟩ z → P z.val := by
    intro z r
    induction r with
    | refl => exact p
    | @tail t w _ e ih => exact step _ t.property _ w.property e ih
  exact h ⟨y,v⟩ (((L.induce A).reachable_iff_reflTransGen ..).mp (b _ _))

theorem carry (a : IsInflation Γ Γ' σv σe) (h : K ∈ Γ.E) (b : x ∈ tilde K) :
    ∃ u ∈ σv x, u ∈ tilde (σe K) := by
  have p : x ∈ Γ.γ K := by rw [← Γ.γ_set K h] at b;exact b
  obtain ⟨i,g,rfl⟩ := List.mem_iff_getElem.mp p
  have m := a.edge_mem _ h
  have k : i < (Γ'.γ (σe K)).length := by
    rw [Γ'.length_γ m,a.edge_size _ h,← Γ.length_γ h]
    exact g
  exact ⟨_,a.ends _ h i g k,by rw [← Γ'.γ_set _ m];exact List.getElem_mem _⟩

theorem adjacent (a : IsInflation Γ Γ' σv σe) (h : K ∈ Γ.E)
    (b : x ∈ tilde K) (c : y ∈ tilde K) : Touches Γ'.skAdj.Adj (σv x) (σv y) := by
  obtain ⟨u,i,l⟩ := carry a h b
  obtain ⟨v,j,r⟩ := carry a h c
  refine ⟨u,i,v,j,?_⟩
  by_cases ne : u = v
  · exact Or.inl ne
  have k := a.edge_mem _ h
  exact Or.inr ⟨ne,Γ'.tilde_subset_V k l,Γ'.tilde_subset_V k r,_,k,l,r⟩

def branch (m : Mosaic G) (n : Mosaic H) (σv : Globe → Set Globe) (d : Dart V) :=
  n.pt ⁻¹' σv (m.pt d)

theorem port_mem (m : Mosaic G) (s : V → Spin) (d : Dart V) :
    m.pt d ∈ (m.slim s).V := mem_range_self d

theorem tied (a : IsInflation (m.slim s) (n.slim t) σv σe) (d : Dart V) :
    Joined (move H) (m.branch n σv d) := by
  have h := m.port_mem s d
  exact (of_preconnected _ (a.vertex_nonempty _ h) (a.vertex_connected _ h)).pull
    n.inj (a.vertex_subset _ h) (fun _ _ => n.step (s := t))

theorem bridges (a : IsInflation (m.slim s) (n.slim t) σv σe) (d : Dart V) :
    Touches (move H) (m.branch n σv d) (m.branch n σv (G.mate d)) := by
  have l := m.bar_slim s d
  have b : m.pt d ∈ tilde (m.bar d) := by rw [m.ends_bar]; exact Or.inl rfl
  have c : m.pt (G.mate d) ∈ tilde (m.bar d) := by rw [m.ends_bar];exact Or.inr rfl
  exact (adjacent a l b c).pull n.inj (a.vertex_subset _ (m.port_mem s d))
    (a.vertex_subset _ (m.port_mem s _)) (fun _ _ => n.step (s := t))

#print axioms bridges
#print axioms tied

end Mosaic

end Cubic

end
end SCG.GMT
