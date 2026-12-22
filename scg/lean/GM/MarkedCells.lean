import GM.MarkedTypes
import GM.ThinShells

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open GraphMinor.GM18 GraphMinor.GM20
namespace Cells
variable {A B : Part} {W : Set ℕ} {L : Set Part}
open Set Halls.Marked
variable {Hot : Set (Option ℕ)} {θ K : ℕ} {X : GradedSurface}

theorem sparse (x : LargeCore p) (Hot : Set (Option ℕ)) : Sparse (plain x).G Hot := by
  intro Z f
  have sub : Halls.Marked.touched (plain x).G Hot Z ⊆ key '' Cells.touched x Z := by
    rintro _ ⟨_,_,v,i,a,rfl,rfl⟩
    exact ⟨i,⟨a,v⟩,rfl⟩
  have t : (Cells.touched x Z).Finite := Set.toFinite _
  exact (ncard_le_ncard sub (t.image _)).trans ((ncard_image_le t).trans (touched_bound x f))

def cold (Hot : Set (Option ℕ)) (L : Set Part) :=
  {C ∈ L | ∃ e ∈ C.edgeSet, e ∉ Hot}

theorem cold_size (d : IsRootedLocation ((plain x).G.slash W) L) :
    (cold Hot L).ncard ≤ ((plain x).G.edgeSet \ Hot).ncard := by
  have z : ∀ C ∈ cold Hot L, ∃ e ∈ C.edgeSet, e ∉ Hot := fun _ h => h.2
  choose! f h n using z
  refine ncard_le_ncard_of_injOn f (fun C u =>
    ⟨(d.isComplemented u.1).le.edgeSet_subset (h C u),n C u⟩) ?_
    (plain x).G.edgeSet_finite.sdiff
  intro C m B v g
  by_contra a
  exact ((d.le_complement m.1 v.1 a).edgeSet_subset (h C m)).2 (g ▸ h B v)

theorem single (a : Atom x A) (l : A ∈ L) (c : A ∉ cold Hot L) :
    Single (plain x).G Hot A := by
  obtain ⟨u,k,i,z,r⟩ := a
  have m : key i ∈ Hot := not_not.mp fun t => c ⟨l,key i,z ▸ mem_singleton _,t⟩
  refine ⟨u,by rw [RootedHypergraph.ncard_rootSet]; exact k,key i,m,z,?_⟩
  rw [r]
  ext v
  exact ((plate x).at_key i v).symm

theorem mark_heart {P' : Plain} {e : Part → Option ℕ}
    (m : IsFine ((plain x).G.slash W) L) (l : Thin x W L)
    (d : IsPatchworkHeart ((plain x).slash W) L e P') (b : IsHulled X P')
    (k : W.ncard < θ) (n : ((plain x).G.edgeSet \ Hot).ncard ≤ K) :
    ∃ M ∈ SurfaceSet X (2*θ+K), Lit (plain x) Hot W L M := by
  obtain ⟨Γ,h,r⟩ := b
  let F := {C ∈ L | Single (plain x).G Hot C}
  have y : e '' F ⊆ P'.G.edgeSet := by
    rw [d.edgeSet_eq_image m]
    exact image_mono (fun _ h => h.1)
  let M : Form ℕ (Option ℕ) := ⟨P',e '' F,y⟩
  refine ⟨M,⟨Γ,h,r,?_,?_⟩,e,d,?_⟩
  · intro c t w q
    obtain ⟨C,g,o⟩ := q
    have a := r.μ_internal c t w
    rw [← o,d.μ_newEdge g.1] at a
    have v := g.2.size
    rwa [RootedHypergraph.ncard_rootSet,a,List.length_map,Side.length_γ (X := X) t] at v
  · have f := d.finite m
    have z : (dirty x W L ∪ cold Hot L).Finite :=
      f.subset (union_subset (fun _ a => a.1) (fun _ a => a.1))
    refine ⟨_,z.image e,(ncard_image_le z).trans ((ncard_union_le ..).trans
      (Nat.add_le_add (l.1.trans (Nat.mul_le_mul_left _ k.le)) ((cold_size d.isRootedLocation).trans n))),?_⟩
    intro c t w q
    have j := h.cell_bijOn.mapsTo t
    rw [d.edgeSet_eq_image m] at j
    obtain ⟨C,hC,v⟩ := j
    refine ⟨C,?_,v⟩
    by_cases b : C ∈ dirty x W L
    · exact Or.inl b
    have a := l.2 d r c t w C hC v.symm b
    exact Or.inr (not_not.mp fun u => q ⟨C,⟨hC,single a hC u⟩,v⟩)
  rintro _ ⟨C,g,rfl⟩
  exact ⟨_,g.1,rfl,g.2⟩

#print axioms mark_heart

end Cells

end
end SCG.GMT
