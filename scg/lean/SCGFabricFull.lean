import SCGFabric

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
namespace Fabric
variable {d : Fabric X T} {i j : I}
def core (d : Fabric X T) : Set d.Pt := {v | ∃ i x, d.old i x = v}

@[simp] theorem core_old (d : Fabric X T) (i : I) (x : X i) : d.old i x ∈ d.core :=
  ⟨i,x,rfl⟩

@[simp] theorem off (d : Fabric X T) (t : Sigma T) : d.tip t ∉ d.core := by
  rintro ⟨i,x,e⟩
  obtain ⟨j,u⟩ := t
  obtain rfl : i = j := congrArg Sigma.fst e
  cases d.inj i e

theorem core_cases {v : d.Pt} (e : v ∉ d.core) : ∃ i t, v = d.tip ⟨i,t⟩ := by
  rcases v with ⟨i,x|t⟩
  · exact (e (d.core_old i x)).elim
  exact ⟨i,t,rfl⟩

theorem from_old (d : Fabric X T) (i : I) (p : Dart (X i)) :
    d.graph.mate (liftDart (d.old i) p) = liftDart (d.old i) ((d.base i).mate p) ∨
    ∃ t b, p = (d.piece i).edge t b ∧
      (d.graph.mate (liftDart (d.old i) p)).1 = d.tip ⟨i,t⟩ := by
  have g := d.normal i _ (d.oldUsed i p)
  by_cases h : (d.piece i).Free p
  · rw [Seat.normal h] at g
    exact Or.inl g
  unfold Seat.Free at h
  push Not at h
  obtain ⟨t,b,e⟩ := h
  subst p
  rw [Seat.special] at g
  exact Or.inr ⟨t,b,rfl,congrArg Prod.fst g⟩

@[simp] theorem terminal0 (d : Fabric X T) (i : I) (t : T i) :
    (d.graph.mate (d.tip ⟨i,t⟩,0)).1 = d.old i ((d.piece i).edge t false).1 :=
  congrArg Prod.fst (d.terminal i t false)
@[simp] theorem terminal1 (d : Fabric X T) (i : I) (t : T i) :
    (d.graph.mate (d.tip ⟨i,t⟩,1)).1 = d.old i ((d.piece i).edge t true).1 :=
  congrArg Prod.fst (d.terminal i t true)
@[simp] theorem terminal2 (d : Fabric X T) (x : Sigma T) :
    (d.graph.mate (d.tip x,2)).1 = d.tip (d.peer x) := congrArg Prod.fst (d.travel x)

theorem full (d : Fabric X T) : d.graph.Full := by
  rintro ⟨v,k⟩
  by_cases h : v ∈ d.core
  · obtain ⟨i,x,rfl⟩ := h
    rcases d.from_old i (x,k) with e|⟨t,b,_,e⟩
    · exact fun g => (d.piece i).reg (x,k) (d.old_inj i ((congrArg Prod.fst e).symm.trans g))
    exact fun g => d.off _ ⟨_,_,g.symm.trans e⟩
  obtain ⟨i,t,rfl⟩ := core_cases h
  rcases slot_cases k with rfl|rfl|rfl
  · rw [terminal0]
    exact fun e => h ⟨_,_,e⟩
  · rw [terminal1]
    exact fun e => h ⟨_,_,e⟩
  rw [terminal2]
  exact fun e => d.apart _ (d.tip_inj e)

theorem fringe (d : Fabric X T) : d.graph.Fringe d.core := by
  refine ⟨d.full,?_,?_⟩
  · rintro _ ⟨i,x,rfl⟩ k l a b
    have one (j) (h : (d.graph.mate (d.old i x,j)).1 ∉ d.core) :
        ∃ t u, (x,j) = (d.piece i).edge t u := by
      rcases d.from_old i (x,j) with e|⟨t,u,v,_⟩
      · exact (h (show (d.graph.mate (liftDart (d.old i) (x,j))).1 ∈ d.core by
          rw [e]; exact d.core_old _ _)).elim
      exact ⟨_,_,v⟩
    obtain ⟨t,u,e⟩ := one k a
    obtain ⟨r,v,g⟩ := one l b
    have u1 : x = ((d.piece i).edge t u).1 := congrArg Prod.fst e
    have v1 : x = ((d.piece i).edge r v).1 := congrArg Prod.fst g
    obtain ⟨rfl,rfl⟩ := (d.piece i).sep (u1.symm.trans v1)
    exact (Prod.mk.inj (e.trans g.symm)).2
  intro v h
  obtain ⟨i,t,rfl⟩ := core_cases h
  rw [terminal0,terminal1,terminal2]
  exact ⟨d.core_old _ _,d.core_old _ _,fun e =>
    Bool.false_ne_true ((d.piece i).sep (d.old_inj i e)).2,d.off _⟩

#print axioms fringe

end Fabric

end
end SCG.Graph
