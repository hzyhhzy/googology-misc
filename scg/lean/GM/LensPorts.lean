import GM.GlobeNormal
import GM.BareTopology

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

theorem surface : IsSurface Globe :=
  ⟨closed.1,closed.2.1,fun x => (closed.2.2 x).isManifoldPoint⟩

theorem empty_side (Φ : GM19.Frame Globe) {K : Set Globe} (h : K ∈ Φ.sides) : False := by
  obtain ⟨x,p⟩ := h.1
  exact no_bd x (h.2.1 p).1

theorem nonborder (h : GM19.Painting.IsBorder K) : False := by
  obtain ⟨x,_,b⟩ := h
  exact no_bd x b

def border : GM19.Frame Globe :=
  (Paint.Bare.thin_companions Globe surface connected).choose

def lens (m : Mosaic G) (s : V → Spin) := (exists_isLensed (m.paint s)).choose

theorem lenses (m : Mosaic G) (s : V → Spin) :
    ∃ L R, IsLensed (m.paint s) (m.lens s) L R := (exists_isLensed (m.paint s)).choose_spec

theorem inner (m : Mosaic G) (s : V → Spin) : IsCore (m.paint s) (m.lens s) :=
  (m.lenses s).choose_spec.choose_spec.isCore

def slim (m : Mosaic G) (s : V → Spin) : GM19.Painting Globe :=
  thinP (m.inner s) (m.paint s).γ (fun _ _ _ => Or.inl rfl)

def hub (m : Mosaic G) (s : V → Spin) (v : V) := core (m.lens s) (m.tri v)

theorem frame (m : Mosaic G) (s : V → Spin) : (m.slim s).Fits border := by
  have k : 0 < Fintype.card V := (by decide : 0 < 5).trans m.g.size
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp k
  obtain ⟨L,R,c⟩ := m.lenses s
  refine ⟨fun x h => (no_bd x (border.V_subset h)).elim,
    fun _ h => (empty_side border h.1).elim, fun _ _ h => (nonborder h).elim,?_,?_⟩
  · exact thin_internally surface (m.internally s v) c (m.paint s).γ
      (fun _ _ _ => Or.inl rfl)
  exact thin_region surface c (m.paint s).γ (fun _ _ _ => Or.inl rfl)

theorem pieces_slim (m : Mosaic G) (s : V → Spin) :
    (m.slim s).E = pieces (m.paint s) (m.lens s) := pieces_eq (m.inner s)

theorem bar_slim (m : Mosaic G) (s : V → Spin) (d) : m.bar d ∈ (m.slim s).E := by
  rw [m.pieces_slim]
  exact Or.inl ((m.paint s).two_mem_sk (m.bar_mem s d) (m.two d))

theorem hub_slim (m : Mosaic G) (s : V → Spin) (v) : m.hub s v ∈ (m.slim s).E := by
  rw [m.pieces_slim]
  exact Or.inr ⟨_,⟨m.tri_mem s v,m.three v⟩,rfl⟩

theorem hub_inj (m : Mosaic G) (s : V → Spin) : Function.Injective (m.hub s) :=
  fun v w h => m.tri_inj (core_injOn (m.inner s) ⟨m.tri_mem s v,m.three v⟩
    ⟨m.tri_mem s w,m.three w⟩ h)

theorem hub_three (m : Mosaic G) (s : V → Spin) (v) : (tilde (m.hub s v)).ncard = 3 := by
  rw [hub,(m.inner s).tilde_core (m.tri_mem s v) (m.three v),m.three]

theorem hub_ends (m : Mosaic G) (s : V → Spin) (v) :
    (m.slim s).γ (m.hub s v) = [m.port s v 0,m.port s v 1,m.port s v 2] := by
  change thinγ _ _ _ _ = _
  rw [hub,thinγ_core (m.inner s) _ (m.tri_mem s v) (m.three v)]
  exact m.march_tri s v

theorem all_hubs (m : Mosaic G) (h : K ∈ (m.slim s).E) (n : (tilde K).ncard = 3) :
    ∃ v, m.hub s v = K := by
  rw [m.pieces_slim] at h
  rcases h with q|⟨c,k,rfl⟩
  · have := ((m.paint s).sk_size q).1
    omega
  obtain ⟨v,rfl⟩ := m.size_three ((m.edge_set s) ▸ k.1) k.2
  exact ⟨v,rfl⟩

#print axioms frame
#print axioms hub_ends

end Mosaic

end Cubic

end
end SCG.GMT
