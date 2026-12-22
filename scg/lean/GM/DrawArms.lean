import GM.DrawLink
import GraphMinor.GM19.CutTwo
import GraphMinor.GM11.Restraints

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
theorem along (m : Mosaic G) (l : Link G v r σ L) (i : Slot) :
    JoinedIn (m.arm l i) (m.pt (v,i)) (m.pt (r,σ i)) := by
  let R (K J : Set Globe) :=
    ∃ u ∈ K, ∃ t ∈ J, JoinedIn (m.arm l i) u t
  have c : ∀ x ∈ L i, ∀ j k, R (m.wire (x,j)) (m.wire (x,k)) := by
    intro x a j k
    refine ⟨_,m.start _,_,m.start _,?_⟩
    exact ((m.disc x).isPathConnected.joinedIn _ (m.inside (x,j)) _ (m.inside (x,k))).mono
      (fun _ h => Or.inr ⟨x,a,h⟩)
  have t : ∀ K ∈ l.wires m.wire i, ∀ x ∈ K, ∀ y ∈ K, JoinedIn (m.arm l i) x y := by
    rintro _ ⟨d,u,rfl⟩ x p y q
    exact ((GM19.isPathConnected_of_line (m.edge d)).joinedIn x p y q).mono
      (fun _ h => Or.inl ⟨_,u,h⟩)
  let P (K : Set Globe) := ∀ u ∈ K, JoinedIn (m.arm l i) (m.pt (v,i)) u
  have step : ∀ K ∈ l.wires m.wire i, ∀ J ∈ l.wires m.wire i, R K J → P K → P J := by
    rintro K _ J h ⟨x,p,y,q,j⟩ a z b
    exact ((a x p).trans j).trans (t J h y q z b)
  have u := (l.test m.edges).mpr (l.ends m.g i).1
  have z := (l.test m.edges).mpr (l.ends m.g i).2
  exact (l.joined m.g m.edges c).go P step _ u (t _ u _ (m.start _)) _ z _ (m.start _)

theorem drawn (m : Mosaic G) (l : Link G v r σ L) (n : v ≠ r) (i : Slot) :
    ∃ J, J ⊆ m.arm l i ∧ IsLineWithEnds J (m.pt (v,i)) (m.pt (r,σ i)) := by
  have h := m.along l i
  have k : m.pt (v,i) ≠ m.pt (r,σ i) := m.inj.ne (fun a => n (congrArg Prod.fst a))
  obtain ⟨e,p,q,a,b,c⟩ := exists_arc_of_path (γ := h.somePath)
    h.somePath.continuous (by simpa using k)
  refine ⟨range e,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,r⟩ := c (mem_range_self x)
    exact r ▸ h.somePath_mem y
  have w : IsArcMap e := ⟨p,q⟩
  simpa only [a,b,Path.source,Path.target] using w.isLineWithEnds

#print axioms drawn

end Mosaic

end Cubic

end
end SCG.GMT
