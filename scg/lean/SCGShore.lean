import SCGRegionMap
import SCGCluster
import SCGMass
import Mathlib.Data.Finset.Max

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
variable [Fintype V]
open Finset

theorem mass.grow (d : s ⊆ t) (a : x ∈ t) (b : x ∉ s) : mass s < mass t := by
  apply card_lt_card
  exact ⟨fun _ e => mem_filter.mpr ⟨mem_univ _,d (mem_filter.mp e).2⟩,
    fun k => b (mem_filter.mp (k (mem_filter.mpr ⟨mem_univ x,a⟩))).2⟩

theorem exists_noncut (j : Joined G.Adj Set.univ) (l : ¬(Set.univ : Set V).Subsingleton) :
    ∃ x : V, Joined G.Adj {x}ᶜ := by
  let d := fun s : Set V => Joined G.Adj s ∧ sᶜ.Nonempty
  have non : (univ.filter d).Nonempty := by
    obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp l
    exact ⟨{x},mem_filter.mpr ⟨mem_univ _,Joined.single x,y,Ne.symm ne⟩⟩
  obtain ⟨s,k,m⟩ := exists_max_image _ mass non
  obtain ⟨h,w⟩ := (mem_filter.mp k).2
  obtain ⟨x,hx⟩ := h.some
  obtain ⟨y,hy⟩ := w
  obtain ⟨i,_,z,_,e,a,b⟩ := j.across (P := (· ∈ s)) (Set.mem_univ x) (Set.mem_univ y) hx hy
  have r : Joined G.Adj (s ∪ {z}) := h.union (Joined.single _) (fun _ _ => Adj.symm)
    ⟨i,a,z,rfl,Or.inr e⟩
  suffices s = {z}ᶜ from ⟨z,this ▸ h⟩
  ext v
  constructor
  · exact fun hv (eq : v = z) => b (eq ▸ hv)
  intro hv
  by_contra n
  exact (mass.grow (s := s) (t := s ∪ {z}) Set.subset_union_left (Or.inr rfl) b).not_ge
    (m _ (mem_filter.mpr ⟨mem_univ _,r,v,fun q => q.elim n hv⟩))

theorem single_width (G : Graph V) (x : V) : G.width {x} ≤ 3 := by
  have k : (G.rim {x}).card ≤ (univ : Finset Slot).card := by
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro p h q k l
    exact Prod.ext ((show p.1 = x from (mem_rim.mp h).1).trans
      (show q.1 = x from (mem_rim.mp k).1).symm) l
  simpa [width,Slot] using k

@[simp] theorem all_width (G : Graph V) : G.width Set.univ = 0 := by
  simp [width,rim,Out]

theorem positive_width (j : Joined G.Adj Set.univ) (l : s.Nonempty) (r : sᶜ.Nonempty) :
    0 < G.width s := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  obtain ⟨v,_,w,_,⟨i,rfl⟩,a,b⟩ := j.across (P := (· ∈ s)) (Set.mem_univ x)
    (Set.mem_univ y) hx hy
  exact card_pos.mpr ⟨(v,i),mem_rim.mpr ⟨a,b⟩⟩

/-- A vertex at a cut point is allowed to be a leaf of the decomposition. -/
structure Shore (G : Graph V) [Fintype V] (s : Set V) : Prop where
  joined : Joined G.Adj s
  out : sᶜ.Nonempty
  back : ¬s.Subsingleton → Joined G.Adj sᶜ
  small : G.width s ≤ 3

theorem shore_one (G : Graph V) (l : ({x}ᶜ : Set V).Nonempty) : G.Shore {x} :=
  ⟨Joined.single x,l,fun h => (h (Set.subsingleton_singleton)).elim,G.single_width _⟩

theorem two_shores (j : Joined G.Adj Set.univ) (l : ¬(Set.univ : Set V).Subsingleton) :
    ∃ σ : V → Bool, ∀ i, G.Shore (zoneOf Set.univ σ i) := by
  obtain ⟨x,h⟩ := exists_noncut j l
  let f := fun v : V => decide (v = x)
  have a : zoneOf Set.univ f true = {x} := by ext; simp [zoneOf,f]
  have b : zoneOf Set.univ f false = {x}ᶜ := by ext; simp [zoneOf,f]
  refine ⟨f,?_⟩
  rintro (_|_)
  · rw [b]
    exact ⟨h,by simp,fun _ => by rw [compl_compl]; exact Joined.single _,
      by rw [width_compl]; exact single_width _ _⟩
  rw [a]
  exact shore_one G h.some

end
end SCG.Graph
