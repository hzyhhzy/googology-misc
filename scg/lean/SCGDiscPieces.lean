import SCGDensity

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
namespace Density

variable {V : Type} {G : Graph V} {p q r s : Finset (Set V)}
  {a b c u v : Set V} {x y : V} {i j k : ℕ}

variable {I : Type} {i' j' : I} {t : Set V}

/-- Count objects by giving each a witness that determines it uniquely. -/
theorem ticket {X Y : Type} [Fintype X] [Fintype Y] (R : X → Y → Prop)
    (ex : ∀ x, ∃ y, R x y) (uniq : ∀ x z y, R x y → R z y → x = z) :
    Fintype.card X ≤ Fintype.card Y := by
  choose f h using ex
  exact Fintype.card_le_of_injective f (fun x z e => uniq _ _ _ (h x) (e.symm ▸ h z))

def Inside (m : Minor (Clique I) G.Adj) (a b : Set V) :=
  ∃ i x, x ∈ m.part i ∩ a ∧ b = cluster G.Adj (m.part i ∩ a) x

abbrev Esc (t a : Set V) := ↥(t \ a) × Slot

theorem same_part {m : Minor (Clique I) G.Adj} (p : u.Nonempty)
    (h : u ⊆ m.part i') (l : u ⊆ m.part j') : i' = j' := by
  obtain ⟨x,x'⟩ := p
  exact m.apart (h x') (l x')

variable [Fintype V] [Fintype I]

def pieces (m : Minor (Clique I) G.Adj) (a : Set V) : Finset (Set V) :=
  (univ.filter fun p : I × V => p.2 ∈ m.part p.1 ∩ a).image
    fun p => cluster G.Adj (m.part p.1 ∩ a) p.2

theorem piece_mem {m : Minor (Clique I) G.Adj} :
    b ∈ pieces m a ↔ Inside m a b := by
  constructor
  · intro h
    obtain ⟨⟨i,x⟩,w,rfl⟩ := mem_image.mp h
    exact ⟨i,x,(mem_filter.mp w).2,rfl⟩
  rintro ⟨i,x,w,rfl⟩
  exact mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩

theorem piece_field (m : Minor (Clique I) G.Adj) (a : Set V) : Field G (pieces m a) := by
  constructor
  · intro b h
    obtain ⟨_,_,w,rfl⟩ := piece_mem.mp h
    exact joined_cluster w
  intro u v x h k l r
  obtain ⟨i,y,_,rfl⟩ := piece_mem.mp h
  obtain ⟨j,z,_,rfl⟩ := piece_mem.mp k
  obtain rfl := m.apart (cluster_sub _ _ _ l).1 (cluster_sub _ _ _ r).1
  exact (cluster_same l).symm.trans (cluster_same r)

theorem piece_le {m : Minor (Clique I) G.Adj} (h : b ∈ pieces m a) : b ⊆ a := by
  obtain ⟨_,_,_,rfl⟩ := piece_mem.mp h
  exact fun _ w => (cluster_sub _ _ _ w).2

theorem through {m : Minor (Clique I) G.Adj} (h : x ∈ m.part i') (l : x ∈ a) :
    ∃ u ∈ pieces m a, x ∈ u ∧ u ⊆ m.part i' := by
  exact ⟨_,piece_mem.mpr ⟨i',x,⟨h,l⟩,rfl⟩,cluster_self ⟨h,l⟩,
    fun _ w => (cluster_sub _ _ _ w).1⟩

theorem esc_card (t a : Set V) : Fintype.card (Esc t a) = 3*mass (t \ a) := by
  rw [←mass.subtype,Fintype.card_prod,Nat.mul_comm]
  congr 2
  apply Subsingleton.elim

theorem piece_count (m : Minor (Clique I) G.Adj) (a : Set V)
    (l : ∀ i, m.part i ⊆ t) : (pieces m a).card ≤ Fintype.card I + 3*mass (t \ a) := by
  let R (b : ↥(pieces m a)) : I ⊕ Esc t a → Prop :=
    Sum.elim (fun i => b.val = m.part i) (fun e => (G.mate (e.1.val,e.2)).1 ∈ b.val)
  rw [←Fintype.card_coe,←esc_card,←Fintype.card_sum]
  apply ticket R
  · intro b
    obtain ⟨i,x,w,e⟩ := piece_mem.mp b.property
    by_cases h : m.part i ⊆ a
    · refine ⟨.inl i,show b.val = m.part i from ?_⟩
      rw [e]
      exact Set.Subset.antisymm (fun _ r => (cluster_sub _ _ _ r).1)
        (fun _ r => ⟨_,fun _ y => ⟨y,h y⟩,m.connected i,w.1,r⟩)
    obtain ⟨y,y',k⟩ := Set.not_subset.mp h
    obtain ⟨u,z,v,s,n,d⟩ := (m.connected i).exit (fun _ _ r => r.symm) w y' k
    obtain ⟨p,r⟩ := d.symm
    refine ⟨.inr (⟨v,l i s,n⟩,p),show (G.mate (v,p)).1 ∈ b.val from ?_⟩
    rwa [e,r]
  intro b c p
  cases p with
  | inl i => exact fun h w => Subtype.ext (Eq.trans h (Eq.symm w))
  | inr e =>
    exact fun h w => Subtype.ext ((piece_field m a).sep b.property c.property
      (x := (G.mate (e.1.val,e.2)).1) h w)

#print axioms piece_count

end Density
end
end SCG.Graph
