import GM.LensPorts

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}
open GM19
variable {K H J : Set Globe} {s : V → Spin}

theorem binary_or_disc (m : Mosaic G) (h : K ∈ (m.slim s).E) :
    (∃ d, m.bar d = K) ∨ ∃ v, closure K ⊆ m.D v := by
  rw [m.pieces_slim] at h
  have inside (c : Set Globe) (a : c ∈ (m.paint s).E) (b : (tilde c).ncard = 3)
      (w : K ⊆ c) : ∃ v, closure K ⊆ m.D v := by
    obtain ⟨v,rfl⟩ := m.size_three ((m.edge_set s) ▸ a) b
    exact ⟨v, (closure_mono w).trans (m.cl_tri v).subset⟩
  rcases h with t|⟨c,a,p⟩
  · rcases (m.paint s).sk_cases t with ⟨a,b⟩|⟨c,a,b,d,_⟩
    · exact Or.inl (m.size_two ((m.edge_set s) ▸ a) b)
    exact Or.inr (inside c a b d)
  exact Or.inr (inside c a.1 a.2 (p ▸ (m.inner s).core_subset a.1 a.2))

/-- Skeleton steps move through a single vertex or traverse a single wire.
This also covers the extra binary edges introduced by thinning. -/
theorem step (m : Mosaic G) (a : (m.slim s).skAdj.Adj (m.pt d) (m.pt e)) :
    d.1 = e.1 ∨ G.mate d = e := by
  obtain ⟨ne,_,_,K,k,u,t⟩ := a
  rcases m.binary_or_disc k with ⟨z,rfl⟩|⟨v,p⟩
  · rw [m.ends_bar] at u t
    have b (d) (h : m.pt d ∈ ({m.pt z,m.pt (G.mate z)} : Set Globe)) :
        d = z ∨ d = G.mate z := by
        rcases h with h|h
        · exact Or.inl (m.inj h)
        exact Or.inr (m.inj h)
    rcases b _ u with rfl|rfl <;> rcases b _ t with rfl|rfl
    · exact (ne rfl).elim
    · exact Or.inr rfl
    · exact Or.inr (G.flip _)
    exact (ne rfl).elim
  exact Or.inl ((m.same (m.inside _) (p u.1)).trans (m.same (p t.1) (m.inside _)))

theorem companion (m : Mosaic G) (s : V → Spin) : Paint.Companions (m.slim s) := by
  intro K h n _
  obtain ⟨v,rfl⟩ := m.all_hubs h n
  have k := m.tri_mem s v
  obtain ⟨f,hf⟩ := (m.paint s).exists_sk_in k
  refine ⟨f,by rw [m.pieces_slim]; exact Or.inl hf.mem,
    (internal_of_three (m.paint s) k (m.three v)).mono_left hf.subset,
    ((m.paint s).sk_size hf.mem).1,?_⟩
  obtain ⟨_,_,_,_,hV,_⟩ := (m.paint s).sk_line hf.mem
  rw [hub,(m.inner s).tilde_core k (m.three v), ← (m.paint s).closure_inter_V k]
  exact fun x hx => ⟨closure_mono hf.subset hx.1,hV hx⟩

theorem hub_oriented {o : SurfaceOrientation Globe} (m : Mosaic G)
    (p : m.aligned o v (s v)) :
    o.pos (closure (m.hub s v)) (m.port s v 0) (m.port s v 1) (m.port s v 2) := by
  have z := m.inner s
  have d := m.tri_mem s v
  have k := z _ d (m.three v)
  rw [hub,z.closure_core d (m.three v)]
  rw [m.cl_tri,m.ends_tri] at k
  have a (i : Slot) : m.port s v i ∈ discBd (m.lens s (m.tri v)) ∩ discBd (m.D v) := by
    have b : m.port s v i ∈ m.ports v := mem_range_self _
    exact ⟨k.2.2.1 b,m.ports_bd _ b⟩
  exact (o.agree _ _ k.1 (m.disc v) k.2.1 _ _ _ (a 0) (a 1) (a 2)
    ((m.port_diff s v).ne (by decide)) ((m.port_diff s v).ne (by decide))
    ((m.port_diff s v).ne (by decide))).mpr p

#print axioms step
#print axioms companion
#print axioms hub_oriented

end Mosaic

end Cubic

end
end SCG.GMT
