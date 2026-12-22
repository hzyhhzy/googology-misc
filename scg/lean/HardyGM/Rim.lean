import HardyGM.Trace
import HardyGM.Slice

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

local notation "𝕀" => unitInterval
variable {n : ℕ} {d d' : Bool} {a b : Fin n × Bool} {u v : 𝕀}

abbrev disk := closedBall (0 : ℂ) 1
def marks (n : ℕ) (u : 𝕀) : Set ℂ := range (fun a : Fin n × Bool => walk a u)
def tips (n : ℕ) := marks n 0 ∪ marks n 1
def paths (n : ℕ) := range (fun a : Fin n × Bool => range (walk a))

theorem disk_bd {z : ℂ} : z ∈ discBd disk ↔ ‖z‖ = 1 := by
  rw [isClosedDisc_closedBall.2,mem_sphere_zero_iff_norm]

theorem disk_int {z : ℂ} : z ∈ discInt disk ↔ ‖z‖ < 1 := by
  rw [discInt,mem_sdiff,disk_bd,mem_closedBall_zero_iff]
  exact (lt_iff_le_and_ne).symm

theorem corner (a : Fin n × Bool) : walk a 0 ∈ tips n := Or.inl ⟨a,rfl⟩
theorem middle (a : Fin n × Bool) : walk a 1 ∈ tips n := Or.inr ⟨a,rfl⟩

theorem walk_tip (h : walk a u ∈ tips n) : u = 0 ∨ u = 1 := by
  rcases h with ⟨b,h⟩ | ⟨b,h⟩
  · exact Or.inl (walk_faithful h.symm)
  exact Or.inr (walk_faithful h.symm)

theorem walk_full (hn : 0 < n) {z} (hz : z ∈ discBd disk) :
    ∃ (a : Fin n × Bool) (u : 𝕀), walk a u = z := by
  let W := fun _ : ℕ => List.replicate n ((0,true) : Letter)
  have l : (W 0).length = n := List.length_replicate
  have ne : W 0 ≠ [] := List.ne_nil_of_length_pos (l.symm ▸ hn)
  have w := disk_bd.mp hz
  obtain ⟨p,k,e,t,g,h,eq⟩ := exists_spt (show (0,z) ∈ Dsk W from ⟨ne,w.le⟩) w
  obtain ⟨d,u,hu⟩ := turn_span g
  have hp : p < n := (lt_length h).trans_le l.le
  refine ⟨(⟨p,hp⟩,d),u,?_⟩
  have j : z = per n (p+t) := by
    have v : z = per (W 0).length (p+t) := congrArg Prod.snd eq
    rwa [l] at v
  change per n (p+turn d u) = z
  rw [hu,j]

theorem path_graph (n : ℕ) : IsGraph (tips n) (paths n) := by
  refine ⟨(finite_range _).union (finite_range _),finite_range _,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    refine ⟨walk a 0,walk a 1,fun q => zero_ne_one (walk_faithful q),
      (walk_arc a).isLineWithEnds,?_⟩
    ext x
    constructor
    · rintro ⟨⟨u,rfl⟩,k⟩
      rcases walk_tip k with rfl | rfl
      · exact Or.inl rfl
      exact Or.inr rfl
    rintro (rfl|rfl)
    · exact ⟨⟨0,rfl⟩,corner a⟩
    exact ⟨⟨1,rfl⟩,middle a⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ t _ ⟨⟨u,rfl⟩,⟨v,j⟩⟩
  by_cases h : u = 0
  · exact h ▸ corner a
  by_cases k : u = 1
  · exact k ▸ middle a
  exact (t (congrArg (fun i => range (walk i)) ((walk_ident j.symm h).2 k))).elim

theorem rim (hn : 0 < n) : Rim disk (tips n) (marks n 0) (paths n) := by
  refine ⟨isClosedDisc_closedBall.1,path_graph n,?_,subset_union_left,?_,?_,?_⟩
  · rintro _ (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact disk_bd.mpr (walk_norm ..)
    exact disk_bd.mpr (walk_norm ..)
  · ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,u,rfl⟩
      exact disk_bd.mpr (walk_norm ..)
    intro h
    obtain ⟨a,u,rfl⟩ := walk_full hn h
    exact ⟨_,⟨a,rfl⟩,u,rfl⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨⟨u,rfl⟩,⟨b,h⟩⟩ _ ⟨⟨v,rfl⟩,⟨b',k⟩⟩
    exact congrArg (walk a) ((walk_faithful h).symm.trans (walk_faithful k))
  let a : Fin n × Bool := (⟨0,hn⟩,true)
  exact ⟨_,corner a,_,middle a,fun k => zero_ne_one (walk_faithful k)⟩

theorem short_range {Y : Type} (f : Fin n × Bool → Y) : (range f).ncard ≤ 2*n := by
  have k : (f '' univ).ncard ≤ (univ : Set (Fin n × Bool)).ncard := ncard_image_le
  simpa [image_univ,ncard_univ,Nat.card_eq_fintype_card,Nat.mul_comm] using k

theorem tips_small (n : ℕ) : (tips n).ncard ≤ 4*n := by
  have k : (marks n 0).ncard ≤ 2*n := short_range _
  have j : (marks n 1).ncard ≤ 2*n := short_range _
  exact (ncard_union_le _ _).trans (by omega)

#print axioms rim
#print axioms tips_small

end Rates.Polygon
end
end SCG.Hardy
