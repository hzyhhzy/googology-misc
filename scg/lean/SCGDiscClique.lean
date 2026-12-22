import SCGNonplanar

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable {I J : Type} {a : List (Dart V)} {k : ℕ}

/-- Pull a clique minor back to an arbitrary set of distinct indices. -/
def restrictClique (m : Minor (Clique I) G.Adj) (f : J → I) (inj : Function.Injective f) :
    Minor (Clique J) G.Adj where
  part i := m.part (f i)
  connected _ := m.connected _
  apart h g := inj (m.apart h g)
  edge _ _ u := m.edge _ _ (fun e => u (inj e))

theorem complete_patch (m : Minor (Clique I) G.Adj) (l r : Slot → I)
    (il : Function.Injective l) (ir : Function.Injective r) (sep : ∀ i j, l i ≠ r j)
    (sub : ∀ i, m.part i ⊆ s) : Nonempty (G.Patch s) := by
  have e (i j : Slot) : ∃ p : Dart V, p.1 ∈ m.part (l i) ∧ (G.mate p).1 ∈ m.part (r j) := by
    obtain ⟨v,a,w,b,c,u⟩ := m.edge_of_ne (sep i j) (sep i j)
    exact ⟨(v,c),a,by rwa [u]⟩
  choose f src dst using e
  exact ⟨⟨fun i => m.part (l i),fun j => m.part (r j),
    fun _ => m.connected _,fun _ => m.connected _,fun a b => il (m.apart a b),
    fun a b => ir (m.apart a b),fun a b => sep _ _ (m.apart a b),
    fun _ => sub _,fun _ => sub _,f,src,dst⟩⟩

variable [Fintype V]

theorem Disc.clique [Fintype I] (d : G.Disc s a) (m : Minor (Clique I) G.Adj)
    (sub : ∀ i, m.part i ⊆ s) : Fintype.card I ≤ 5 := by
  by_contra! h
  let l := fun i : Slot => (Fintype.equivFin I).symm ⟨i.val,by omega⟩
  let r := fun i : Slot => (Fintype.equivFin I).symm ⟨i.val+3,by omega⟩
  have il : Function.Injective l := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val (Fintype.card I)) ((Fintype.equivFin I).symm.injective e))
  have ir : Function.Injective r := by
    intro i j e
    have w : i.val+3 = j.val+3 := congrArg Fin.val ((Fintype.equivFin I).symm.injective e)
    exact Fin.ext (by omega)
  have sep (i j : Slot) : l i ≠ r j := by
    intro e
    have w : i.val = j.val+3 := congrArg Fin.val ((Fintype.equivFin I).symm.injective e)
    omega
  obtain ⟨p⟩ := complete_patch m l r il ir sep sub
  exact p.impossible d

/-- The arms are arbitrary, including nonplanar. The cyclic order
of their incidences is represented by increasing group numbers. -/
structure Enclosure (G : Graph V) (s : Set V) (k : ℕ) where
  belt : List (Dart V)
  disc : G.Disc s belt
  group : V → ℕ
  order : Bit.Ordered (fun p => group (G.mate p).1) belt
  same : ∀ x y, x ∉ s → y ∉ s → G.Adj x y → group x = group y
  size : ∀ i, G.width {x | x ∉ s ∧ group x = i} ≤ k

namespace Enclosure

def frame (e : G.Enclosure s k) : Rim G.Adj k where
  symm _ _ u := u.symm
  core := s
  group := e.group
  high := univ.sup e.group
  port := G.doors s (fun p => e.group (G.mate p).1)
  bound := by
    rintro _ w ⟨p,_,_,rfl⟩
    exact le_sup (mem_univ _)
  capacity := by
    intro i
    let A := {x | x ∉ s ∧ e.group x = i}
    refine ⟨(G.rim A).image (fun p => (G.mate p).1),card_image_le.trans (e.size i),?_⟩
    rintro w ⟨p,h,rfl,t⟩
    refine mem_image.mpr ⟨G.mate p,mem_rim.mpr ⟨⟨h.2,t⟩,?_⟩,by simp⟩
    rw [flip_flip]
    exact fun m => m.1 h.1
  same := e.same
  reach := by
    rintro x y l r ⟨i,rfl⟩
    exact ⟨(x,i),⟨l,r⟩,rfl,rfl⟩
  disk := e.disc.cross e.order

theorem grid (e : G.Enclosure s k) {n : ℕ} (m : Minor (Grid (n := n)) G.Adj)
    (h : ∀ i, Meets (m.part i) s) (g : ∀ i, Meets (m.part i) sᶜ) : n ≤ 3*k :=
  Rim.Spans.grid (D := e.frame) (m := m) ⟨h,g⟩

theorem clique [Fintype I] (e : G.Enclosure s k) (m : Minor (Clique I) G.Adj)
    (h : ∀ i, Meets (m.part i) s) : Fintype.card I ≤ 3*k + 5 := by
  let P := fun i => m.part i ⊆ s
  have u : Fintype.card {i // P i} ≤ 5 :=
    e.disc.clique (restrictClique m (Subtype.val (p := P)) Subtype.val_injective)
      (fun i => i.property)
  let M := restrictClique m (Subtype.val (p := fun i => ¬P i)) Subtype.val_injective
  have t : e.frame.Spans M := by
    refine ⟨fun i => h i.val,?_⟩
    intro i
    by_contra f
    exact i.property (fun a ha => by_contra fun no => f ⟨a,ha,no⟩)
  have l := t.clique
  rw [Fintype.card_subtype_compl] at l
  omega

#print axioms grid
#print axioms clique
end Enclosure

end
end SCG.Graph
