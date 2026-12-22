import SCGRim

namespace SCG
noncomputable section
open scoped Classical
variable {V W I J : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t u : Set V} {x y z : V}
namespace Rim
variable {k : ℕ} {m : Minor R S} {D : Rim S k}
variable {i j : V} {a b : ℕ} {u v : W}

theorem Spans.half (h : D.Spans m) (p : u ∈ m.part i) (q : u ∈ D.core)
    (n : v ∉ D.core) (e : S u v) (j : V) :
    D.Chord m (D.land m i u) (D.land m j v) := by
  rw [outer_land _ _ n]
  refine ⟨D.cell m i u,fun _ g => (in_cell g).2,joined_cluster ⟨p,q⟩,
    h.cell_port p q,⟨u,cluster_self ⟨p,q⟩,D.reach u v q n e⟩,?_⟩
  exact fun x l => ⟨i,(in_cell l).1,Or.inl (same_land l)⟩

theorem Spans.link (h : D.Spans m) (p : u ∈ m.part i) (q : v ∈ m.part j)
    (e : S u v) : Close (D.Chord m) (D.land m i u) (D.land m j v) := by
  by_cases x : u ∈ D.core
  · right
    by_cases y : v ∈ D.core
    swap
    · exact h.half p x y e j
    have up : u ∈ D.cell m i u := cluster_self ⟨p,x⟩
    have vq : v ∈ D.cell m j v := cluster_self ⟨q,y⟩
    have con : Joined S (D.cell m i u ∪ D.cell m j v) :=
      (joined_cluster (R := S) (show u ∈ m.part i ∩ D.core from ⟨p,x⟩)).union
        (joined_cluster (R := S) (show v ∈ m.part j ∩ D.core from ⟨q,y⟩)) D.symm ⟨u,up,v,vq,Or.inr e⟩
    obtain ⟨c,m1,l⟩ := h.cell_port p x
    obtain ⟨d,m2,r⟩ := h.cell_port q y
    refine ⟨_,?_,con,⟨c,.inl m1,l⟩,⟨d,.inr m2,r⟩,?_⟩
    · rintro z (f|f)
      · exact (in_cell f).2
      exact (in_cell f).2
    rintro z (f|f)
    · exact ⟨i,(in_cell f).1,Or.inl (same_land f)⟩
    exact ⟨j,(in_cell f).1,Or.inr (same_land f)⟩
  by_cases y : v ∈ D.core
  · exact Or.inr (h.half q y x (D.symm _ _ e) i).rev
  exact Or.inl (by rw [outer_land _ _ x,outer_land _ _ y,D.same _ _ x y e])

def trace (D : Rim S k) (m : Minor R S) (i : V) := D.land m i '' m.part i

theorem Spans.joined (h : D.Spans m) (i : V) : Joined (D.Chord m) (D.trace m i) :=
  (m.connected i).image _ (fun _ p _ q e => h.link p q e)

theorem Spans.touch (h : D.Spans m) (i j : V) (e : R i j) :
    Touches (D.Chord m) (D.trace m i) (D.trace m j) := by
  obtain ⟨x,a,y,b,t⟩ := m.edge _ _ e
  rcases t with rfl|t
  · obtain rfl := m.apart a b
    exact Touches.meet (x := D.land m i x) ⟨x,a,rfl⟩ ⟨x,a,rfl⟩
  exact ⟨_,⟨x,a,rfl⟩,_,⟨y,b,rfl⟩,h.link a b t⟩

theorem Spans.port (h : D.Spans m) (v : a ∈ D.trace m i) : Meets (m.part i) (D.port a) := by
  obtain ⟨u,p,rfl⟩ := v
  exact h.carries p

theorem Spans.hit (h : D.Spans m) {B : I → Set V} (b : Bramble R B) :
    ∃ a c d, ∀ i, ∃ x ∈ B i, a ∈ D.trace m x ∨ c ∈ D.trace m x ∨ d ∈ D.trace m x := by
  have v := b.push (D.trace m) h.joined h.touch
  obtain ⟨a,c,d,g⟩ := (D.chords m).hit v D.high (by
    rintro i j ⟨U,_,_,_,⟨x,_,hx⟩,_⟩
    exact D.bound _ _ hx) (by
    rintro i j ⟨t,_,ht⟩
    obtain ⟨x,_,hx⟩ := h.port ht
    exact D.bound _ _ hx)
  refine ⟨a,c,d,?_⟩
  intro i
  rcases g i with ⟨x,r,s⟩|⟨x,r,s⟩|⟨x,r,s⟩
  · exact ⟨x,r,Or.inl s⟩
  · exact ⟨x,r,Or.inr (Or.inl s)⟩
  exact ⟨x,r,Or.inr (Or.inr s)⟩

open Finset
theorem Spans.capacity [Fintype V] (h : D.Spans m) (a : ℕ) :
    (univ.filter fun i => a ∈ D.trace m i).card ≤ k := by
  obtain ⟨s,g,ss⟩ := D.capacity a
  let T := {i : V // a ∈ D.trace m i}
  choose f hf u using fun t : T => h.port t.property
  have inj : Function.Injective (fun t => (⟨f t,ss _ (u t)⟩ : ↥s)) := by
    intro t z e
    have eq : f t = f z := congrArg Subtype.val e
    have l := hf t
    rw [eq] at l
    exact Subtype.ext (m.apart l (hf z))
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at b
  rw [← Fintype.card_subtype]
  exact b.trans g

theorem Spans.pierce [Fintype V] (h : D.Spans m) {B : I → Set V} (b : Bramble R B) :
    ∃ t : Finset V, t.card ≤ 3*k ∧ ∀ i, ∃ x ∈ B i, x ∈ t := by
  obtain ⟨a,c,d,g⟩ := h.hit b
  let t (i : ℕ) := univ.filter fun v => i ∈ D.trace m v
  refine ⟨t a ∪ t c ∪ t d,?_,?_⟩
  · have l : (t a).card ≤ k := h.capacity a
    have u : (t c).card ≤ k := h.capacity c
    have w : (t d).card ≤ k := h.capacity d
    have z := card_union_le (t a ∪ t c) (t d)
    have e := card_union_le (t a) (t c)
    omega
  intro i
  obtain ⟨x,r,s⟩ := g i
  exact ⟨x,r,by simpa [t,or_assoc] using s⟩

#print axioms Spans.pierce

end Rim

end
end SCG
