import GM.DrawArms
import GraphMinor.GM22.Section8b3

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
/-- The other closed disc with the root boundary. -/
structure Outside (m : Mosaic G) (r : V) where
  B : Set Globe
  disc : IsClosedDisc B
  bd : discBd B = discBd (m.D r)
  cover : B ∪ m.D r = univ

theorem outside (m : Mosaic G) (r : V) : Nonempty (m.Outside r) := by
  obtain ⟨X,Y,_,a,b,k,h,e,_,_,u⟩ :=
    sphere_disc Globe sphere _ (m.disc r).isOArc_discBd
  rcases u _ (m.disc r) rfl with w|w
  · exact ⟨⟨Y,b,h,by rw [w,union_comm,e]⟩⟩
  exact ⟨⟨X,a,k,by rw [w,e]⟩⟩

theorem in_outer (z : m.Outside r) (n : v ≠ r) : m.D v ⊆ z.B \ discBd z.B := by
  rw [z.bd]
  intro x h
  have k := fun t => disjoint_left.mp (m.sep n) h t
  have p : x ∈ z.B ∪ m.D r := z.cover.symm ▸ mem_univ _
  exact ⟨p.resolve_right k,fun q => k (discBd_subset _ q)⟩

theorem outer_end (z : m.Outside r) (l : Link G v r σ L) (n : v ≠ r) (i : Slot) :
    m.arm l i ∩ discBd z.B = {m.pt (r,σ i)} := by
  rw [z.bd]
  refine Subset.antisymm ((inter_subset_inter_right _ (discBd_subset _)).trans
    (m.on_target l n i).subset) ?_
  exact singleton_subset_iff.mpr ⟨m.used_pt (l.ends m.g i).2,m.onBd (r,σ i)⟩

theorem arm_in (z : m.Outside r) (l : Link G v r σ L) (n : v ≠ r) (i : Slot) :
    m.arm l i ⊆ z.B := by
  intro x hx
  have p : x ∈ z.B ∪ m.D r := z.cover.symm ▸ mem_univ _
  rcases p with h|h
  · exact h
  have u := mem_singleton_iff.mp ((m.on_target l n i).subset ⟨hx,h⟩)
  rw [u]
  exact discBd_subset _ (by rw [z.bd]; exact m.onBd (r,σ i))

def aligned (m : Mosaic G) (o : GM19.SurfaceOrientation Globe) (v : V) (σ : Spin) : Prop :=
  o.pos (m.D v) (m.pt (v,σ.symm 0)) (m.pt (v,σ.symm 1)) (m.pt (v,σ.symm 2))

theorem transport (z : m.Outside r) (o : GM19.SurfaceOrientation Globe)
    (n : v ≠ r) (p : paths G v r σ) :
    m.aligned o v σ ↔ o.pos z.B (m.pt (r,0)) (m.pt (r,1)) (m.pt (r,2)) := by
  obtain ⟨L,l⟩ := p
  choose J hJ a using m.drawn l n
  have q := GM22.orient_pos_of_three_lines_between_discs o z.disc (m.disc v) (in_outer z n)
    (L := fun i => J (σ.symm i)) (s := fun k => m.pt (v,σ.symm k)) (t' := fun k => m.pt (r,k))
    (fun i => (hJ _).trans (arm_in z l n _))
    (fun i => by simpa only [Equiv.apply_symm_apply] using a (σ.symm i))
    (fun i => m.onBd (v,σ.symm i))
    (fun i => Subset.antisymm ((inter_subset_inter_left _ (hJ _)).trans (m.on_source l n _).subset)
      (singleton_subset_iff.mpr ⟨(a _).left_mem,m.inside (v,σ.symm i)⟩))
    (fun i => by
      have b : J (σ.symm i) ∩ discBd z.B = {m.pt (r,σ (σ.symm i))} :=
        Subset.antisymm ((inter_subset_inter_left _ (hJ _)).trans
          (outer_end z l n _).subset) (singleton_subset_iff.mpr
            ⟨(a _).right_mem,by rw [z.bd]; exact m.onBd (r,_)⟩)
      simpa only [Equiv.apply_symm_apply] using b)
    (fun i j h => (m.apart l n (σ.symm.injective.ne h)).mono (hJ _) (hJ _))
  exact q

#print axioms transport

end Mosaic

end Cubic

end
end SCG.GMT
