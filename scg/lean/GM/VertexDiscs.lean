import GM.SpherePorts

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
namespace Sketch
variable {f : Sketch G}
-- Adapted from GraphMinor/GM12/Section4VertexDiscs.lean (exists_vertex_disc_family).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

structure Discs (f : Sketch G) where
  D : V → Set Globe
  disc : ∀ v, IsClosedDisc (D v)
  mem : ∀ v, f.pt v ∈ interior (D v)
  away : ∀ {v d}, v ≠ d.1 → v ≠ (G.mate d).1 → Disjoint (D v) (f.line d)
  sep : Pairwise (fun v w => Disjoint (D v) (D w))

theorem discs (f : Sketch G) : Nonempty f.Discs := by
  obtain ⟨U, hU, hUdisj⟩ := (finite_range f.pt).t2_separation
  have hex : ∀ v, ∃ D : Set Globe, IsClosedDisc D ∧ f.pt v ∈ interior D ∧ D ⊆ U (f.pt v) ∧
      ∀ d, v ≠ d.1 → v ≠ (G.mate d).1 → Disjoint D (f.line d) := by
    intro v
    let F := {d : Dart V | v ≠ d.1 ∧ v ≠ (G.mate d).1}
    let Z := ⋃ d ∈ F, f.line d
    have hZ : IsClosed Z := (F.toFinite).isClosed_biUnion fun d _ => (f.arc d).isCompact.isClosed
    have hvZ : f.pt v ∉ Z := by
      intro hvZ
      obtain ⟨d, ⟨l, r⟩, h⟩ := mem_iUnion₂.mp hvZ
      exact r ((f.avoid h).resolve_left l)
    have hO := (hU (f.pt v)).2.inter hZ.isOpen_compl
    obtain ⟨D, _, hD, hD'o, hvD', hD'D, hDO, _⟩ :=
      GM11.exists_closedDisc_nbhd closed hO ⟨(hU _).1, hvZ⟩
    refine ⟨D, hD, interior_maximal hD'D hD'o hvD', hDO.trans inter_subset_left, ?_⟩
    intro d l r
    exact disjoint_left.mpr (fun _ x y => (hDO x).2 (mem_iUnion₂.mpr ⟨d,⟨l,r⟩,y⟩))
  choose D hD hvD hDU hDoff using hex
  exact ⟨⟨D,hD,hvD,fun {_ _} => hDoff _ _,fun v w h =>
    (hUdisj (mem_range_self v) (mem_range_self w) (f.inj.ne h)).mono (hDU v) (hDU w)⟩⟩

variable (D : f.Discs)

structure Cut (D : f.Discs) (d : Dart V) where
  J : Set Globe
  s : Globe
  t : Globe
  sub : J ⊆ f.line d
  arc : IsLineWithEnds J s t
  fst : s ∈ frontier (D.D d.1)
  snd : t ∈ frontier (D.D (G.mate d).1)
  left : J ∩ D.D d.1 = {s}
  right : J ∩ D.D (G.mate d).1 = {t}

theorem cut (g : Sound G) (d : Dart V) : Nonempty (Cut D d) := by
  obtain ⟨a, ha, har, ha0, ha1⟩ := (f.arc d).exists_arc
  obtain ⟨b, hb, hba, hb0, hb1, hbD, hbE⟩ := GM12.exists_residual_arc_between_closed_sets ha
    (D.disc _).isClosed (D.disc _).isClosed (D.sep (g.full d).symm)
    (ha0 ▸ interior_subset (D.mem _)) (ha1 ▸ interior_subset (D.mem _))
  exact ⟨⟨_,_,_,hba.trans har.subset,hb.isLineWithEnds,hb0,hb1,hbD,hbE⟩⟩

#print axioms discs
#print axioms cut

end Sketch

end Cubic

end
end SCG.GMT
