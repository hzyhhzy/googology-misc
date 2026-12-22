import GM.Arrange
import GraphMinor.GM19.ThinPainting
import GraphMinor.GM11.RadialChord
import GraphMinor.GM17.ReplaceDisc

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}
open GM19
variable {K H J : Set Globe} {s : V → Spin}

def nodes (m : Mosaic G) := range m.pt
def tri (m : Mosaic G) (v : V) := m.D v \ m.nodes
def bar (m : Mosaic G) (d : Dart V) := m.wire d \ m.nodes
def ports (m : Mosaic G) (v : V) := range (fun i : Slot => m.pt (v,i))

theorem port_inj (m : Mosaic G) (v : V) : Function.Injective (fun i : Slot => m.pt (v,i)) :=
  fun _ _ h => congrArg Prod.snd (m.inj h)

theorem ports_bd (m : Mosaic G) (v : V) : m.ports v ⊆ discBd (m.D v) := by
  rintro _ ⟨i,rfl⟩
  exact m.onBd (v,i)

theorem tri_eq (m : Mosaic G) (v : V) : m.tri v = m.D v \ m.ports v := by
  ext x
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l,by rintro ⟨i,rfl⟩; exact h (mem_range_self (v,i))⟩
  rintro ⟨l,h⟩
  refine ⟨l,?_⟩
  rintro ⟨⟨w,j⟩,rfl⟩
  have b : v = w := m.same l (m.inside (w,j))
  exact h ⟨j,by rw [b]⟩

theorem bar_eq (m : Mosaic G) (d) :
    m.bar d = m.wire d \ {m.pt d,m.pt (G.mate d)} := by
  ext x
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,?_⟩
    rintro (rfl|rfl)
    · exact h (mem_range_self _)
    exact h (mem_range_self _)
  rintro ⟨l,h⟩
  refine ⟨l,?_⟩
  rintro ⟨e,rfl⟩
  exact h ((m.hit (m.start e) l).imp (congrArg _) (congrArg _))

theorem pc_tri (m : Mosaic G) (v) : IsPathConnected (m.tri v) := by
  rw [m.tri_eq]
  exact isPathConnected_disc_sdiff (m.disc _) (m.ports_bd _)

theorem pc_bar (m : Mosaic G) (d) : IsPathConnected (m.bar d) := by
  rw [m.bar_eq]
  exact GM11.isPathConnected_sdiff_pair (m.edge d)

theorem cl_tri (m : Mosaic G) (v) : closure (m.tri v) = m.D v := by
  rw [m.tri_eq]
  exact closure_disc_sdiff (m.disc _) (m.ports_bd _)

theorem cl_bar (m : Mosaic G) (d) : closure (m.bar d) = m.wire d := by
  rw [m.bar_eq]
  exact GM11.closure_sdiff_pair (m.edge d)

theorem ends_tri (m : Mosaic G) (v) : tilde (m.tri v) = m.ports v := by
  rw [tilde,m.cl_tri,m.tri_eq,sdiff_sdiff_right_self,inter_eq_self_of_subset_right
    ((m.ports_bd v).trans (discBd_subset _))]

theorem ends_bar (m : Mosaic G) (d) : tilde (m.bar d) = {m.pt d,m.pt (G.mate d)} := by
  rw [tilde,m.cl_bar,m.bar_eq,sdiff_sdiff_right_self,inter_eq_self_of_subset_right
    (pair_subset (m.start d) (m.edge d).right_mem)]

theorem three (m : Mosaic G) (v) : (tilde (m.tri v)).ncard = 3 := by
  rw [m.ends_tri,ports,ncard_range_of_injective (m.port_inj v)]
  exact (Nat.card_eq_fintype_card).trans (Fintype.card_fin 3)

theorem two (m : Mosaic G) (d) : (tilde (m.bar d)).ncard = 2 := by
  rw [m.ends_bar]
  exact ncard_pair (m.inj.ne (m.g.full.used d).symm)

#print axioms three
#print axioms two

end Mosaic

end Cubic

end
end SCG.GMT
