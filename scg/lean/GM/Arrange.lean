import GM.RootDisc
import GraphMinor.GM22.Section8To13d1
import GraphMinor.GM19.Section4b
import GM.Routes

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

def standard : SurfaceOrientation Globe := GM22.nonempty_sphereOrientation.some

def orient : Bool → SurfaceOrientation Globe
  | false => standard
  | true => orientationOfPartial (standard.isPartial univ).rev

theorem directions (m : Mosaic G) (r : V) (o : SurfaceOrientation Globe) {B : Set Globe}
    (d : IsClosedDisc B) (h : discBd B = discBd (m.D r)) :
    o.pos B (m.pt (r,0)) (m.pt (r,1)) (m.pt (r,2)) ∨
    o.pos B (m.pt (r,0)) (m.pt (r,2)) (m.pt (r,1)) := by
  have b (i : Slot) : m.pt (r,i) ∈ discBd B := by rw [h]; exact m.onBd (r,i)
  have a {i j : Slot} (x : i ≠ j) : m.pt (r,i) ≠ m.pt (r,j) :=
    m.inj.ne (fun y => x (congrArg Prod.snd y))
  exact o.pos_or d (b 0) (b 1) (b 2) (a (by decide)) (a (by decide)) (a (by decide))

theorem root_order (m : Mosaic G) (r : V) (o : SurfaceOrientation Globe) :
    ∃ κ : Spin, m.aligned o r κ := by
  rcases m.directions r o (m.disc r) rfl with p|p
  · exact ⟨1,p⟩
  exact ⟨Equiv.swap 1 2,p⟩

theorem choose_side (z : m.Outside r) :
    ∃ b, (orient b).pos z.B (m.pt (r,0)) (m.pt (r,1)) (m.pt (r,2)) := by
  rcases m.directions r standard z.disc z.bd with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

/-- All discs have the same orientation *and* the order on each nonroot
disc gives a legal numbering, witnessed by a link back to the root. -/
theorem arrange (m : Mosaic G) (r : V) :
    ∃ (b : Bool) (s : V → Spin), (∀ v, m.aligned (orient b) v (s v)) ∧
      ∀ v, v ≠ r → paths G v r (s v) := by
  obtain ⟨z⟩ := m.outside r
  obtain ⟨b,q⟩ := choose_side z
  have p : ∀ v, ∃ σ, m.aligned (orient b) v σ ∧ (v ≠ r → paths G v r σ) := by
    intro v
    by_cases n : v = r
    · subst v
      obtain ⟨κ,k⟩ := m.root_order r (orient b)
      exact ⟨κ,k,fun a => (a rfl).elim⟩
    obtain ⟨σ,h⟩ := m.g.paths n
    exact ⟨σ,(transport z _ n h).mpr q,fun _ => h⟩
  choose s h k using p
  exact ⟨b,s,h,k⟩

#print axioms arrange

end Mosaic

end Cubic

end
end SCG.GMT
