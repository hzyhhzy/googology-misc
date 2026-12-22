import SCGLocate

/-! Uniqueness and direction of the images of adjacent parts. -/
namespace SCG.Graph
noncomputable section
variable {I J V W : Type} {X : I → Type} {Y : J → Type} {G : Graph V} {H : Graph W}
  {K : ∀ i : I, Graph (X i)} {L : ∀ j : J, Graph (Y j)} {f : V → W}

def Bulk (s : Set V) := ∀ t u : Set V, t.Subsingleton → u.Subsingleton →
  ∃ x ∈ s, x ∉ t ∧ x ∉ u

theorem Bulk.of_three {s : Set V} {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Bulk s := by
  intro t u r k
  by_contra! h
  have cover {x} (hx : x ∈ s) : x ∈ t ∨ x ∈ u := or_iff_not_imp_left.mpr (h x hx)
  have d {x y} (ne : x ≠ y) (tx : x ∈ t) (sy : y ∈ s) : y ∈ u :=
    (cover sy).resolve_left fun ty => ne (r tx ty)
  have e {x y} (ne : x ≠ y) (ux : x ∈ u) (sy : y ∈ s) : y ∈ t :=
    (cover sy).resolve_right fun uy => ne (k ux uy)
  rcases cover ha with p|p
  · exact bc (k (d ab p hb) (d ac p hc))
  exact bc (r (e ab p hb) (e ac p hc))

theorem Bulk.mono {s t : Set V} (h : Bulk s) (st : s ⊆ t) : Bulk t := by
  intro a b u v
  obtain ⟨x,hx,r,p⟩ := h a b u v
  exact ⟨x,st hx,r,p⟩

theorem Bulk.avoid {s : Set V} (h : Bulk s) {X : Type} {g : V → X}
    (inj : Function.Injective g) (y : X) : ∃ x ∈ s, g x ≠ y := by
  obtain ⟨x,l,p,_⟩ := h (g ⁻¹' {y}) ∅ (Set.subsingleton_singleton.preimage inj) Set.subsingleton_empty
  exact ⟨x,l,p⟩

namespace Atlas

def Core (d : Atlas G K) (i : I) := {x : X i | (fiber (d.site i) x).Subsingleton}

/-- Adjacent positions with the common three-edge cut oriented from i to j.
The slot x is the vertex of the i-torso replaced by the j-branch. -/
def Adj (d : Atlas G K) (i j : I) (x : X i) (y : X j) :=
  ∀ v, d.site i v = x ↔ d.site j v ≠ y

def Towards (d : Atlas G K) (i j : I) (x : X i) :=
  ∃ y, ∀ v, d.site i v = x ∨ d.site j v = y

theorem Adj.symm {d : Atlas G K} {i j : I} {x : X i} {y : X j}
    (h : d.Adj i j x y) : d.Adj j i y x := by
  intro v
  rw [ne_eq,h v,ne_eq,not_not]

theorem Adj.towards {d : Atlas G K} {i j : I} {x : X i} {y : X j}
    (h : d.Adj i j x y) : d.Towards i j x := by
  exact ⟨y,fun v => or_iff_not_imp_right.mpr (h v).mpr⟩

theorem Towards.unique {d : Atlas G K} {i j : I} {x x' : X i}
    (h : d.Towards i j x) (k : d.Towards i j x') : x = x' := by
  obtain ⟨y,u⟩ := h
  obtain ⟨z,v⟩ := k
  obtain ⟨w,r,t⟩ := d.third j y z
  exact ((u w).resolve_right r).symm.trans ((v w).resolve_right t)

theorem Adj.noncore {d : Atlas G K} {i j : I} {x : X i} {y : X j}
    (h : d.Adj i j x y) : x ∉ d.Core i := by
  obtain ⟨w,l,_⟩ := d.third j y y
  obtain ⟨v,k,ne⟩ := d.third j y (d.site j w)
  exact fun hc => ne (congrArg (d.site j) (hc ((h v).mpr k) ((h w).mpr l)))

theorem same_place (d : Atlas H L) {a b : V → W} {i j : J}
    (m : d.At a i) (n : d.At b j) (h : Bulk {v | a v = b v}) : i = j := by
  by_contra ne
  obtain ⟨x,y,u⟩ := d.apart i j ne
  obtain ⟨v,e,l,r⟩ := h ((d.site i ∘ a) ⁻¹' {x}) ((d.site j ∘ b) ⁻¹' {y})
    (Set.subsingleton_singleton.preimage m) (Set.subsingleton_singleton.preimage n)
  have k : a v = b v := e
  exact r (k ▸ (u (a v)).resolve_left l : d.site j (b v) = y)

structure Flexible (d : Atlas G K) : Prop where
  onto : ∀ i, Function.Surjective (d.site i)
  core : ∀ i, Bulk (d.Core i)
  lift : ∀ i (g : X i → V), Function.RightInverse g (d.site i) →
    Nonempty (Routing (K i) G g)

namespace Flexible

variable {d : Atlas G K} (m : d.Flexible)
include m

theorem section_exists (i : I) : ∃ g, Function.RightInverse g (d.site i) := by
  choose g hg using m.onto i
  exact ⟨g,hg⟩

theorem agree {i : I} {g h : X i → V}
    (u : Function.RightInverse g (d.site i)) (v : Function.RightInverse h (d.site i)) :
    Bulk {x | f (g x) = f (h x)} :=
  (m.core i).mono fun x hx => congrArg f (hx (u x) (v x))

end Flexible

end Atlas
#print axioms Atlas.same_place
end
end SCG.Graph
