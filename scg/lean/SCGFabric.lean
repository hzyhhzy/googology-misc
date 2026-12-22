import SCGResidual

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
/-- Join the spare darts of the pieces in pairs. Two spare darts
on the same piece may also be paired. -/
structure Fabric (X T : I → Type) where
  base : ∀ i, Graph (X i)
  piece : ∀ i, Seat (base i) (T i)
  peer : Sigma T → Sigma T
  flip : Function.Involutive peer
  apart : ∀ p, peer p ≠ p

namespace Fabric
variable {d : Fabric X T} {i j : I}
abbrev Pt (_d : Fabric X T) := Σ i, X i ⊕ T i
def atV (d : Fabric X T) (i : I) (x : X i ⊕ T i) : d.Pt := ⟨i,x⟩
def old (d : Fabric X T) (i : I) (x : X i) := d.atV i (.inl x)
def tip (d : Fabric X T) (p : Sigma T) := d.atV p.1 (.inr p.2)
def socket (d : Fabric X T) (p : Sigma T) : Dart d.Pt := (d.tip p,2)

theorem inj (d : Fabric X T) (i : I) : Function.Injective (d.atV i) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

theorem old_inj (d : Fabric X T) (i : I) : Function.Injective (d.old i) :=
  (d.inj i).comp Sum.inl_injective

theorem tip_inj (d : Fabric X T) : Function.Injective d.tip := by
  rintro ⟨i,t⟩ ⟨j,u⟩ e
  obtain rfl : i = j := congrArg Sigma.fst e
  have g : t = u := Sum.inr.inj (d.inj i e)
  rw [g]

theorem disjoint (d : Fabric X T) (h : i ≠ j) :
    Disjoint (Set.range (d.atV i)) (Set.range (d.atV j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  exact h (congrArg Sigma.fst e.symm)

def mate (d : Fabric X T) : Dart d.Pt → Dart d.Pt
  | (⟨i,x⟩,k) =>
    if (d.piece i).graph.Used (x,k) then
      liftDart (d.atV i) ((d.piece i).mate (x,k))
    else match x with
      | .inl _ => (⟨i,x⟩,k)
      | .inr t => d.socket (d.peer ⟨i,t⟩)

theorem normal (d : Fabric X T) (i : I) (p : Dart (X i ⊕ T i))
    (h : (d.piece i).graph.Used p) :
    d.mate (liftDart (d.atV i) p) = liftDart (d.atV i) ((d.piece i).mate p) := by
  obtain ⟨x,k⟩ := p
  simp only [liftDart,atV,mate,h,if_true]

@[simp] theorem move (d : Fabric X T) (p : Sigma T) :
    d.mate (d.socket p) = d.socket (d.peer p) := by
  obtain ⟨i,t⟩ := p
  have no : ¬(d.piece i).graph.Used (Sum.inr t,2) := fun h => h rfl
  simp only [socket,tip,atV,mate,no,if_false]

theorem cases_dart (d : Fabric X T) (p : Dart d.Pt) :
    (∃ i q, (d.piece i).graph.Used q ∧ p = liftDart (d.atV i) q) ∨ ∃ x, p = d.socket x := by
  obtain ⟨⟨i,x⟩,k⟩ := p
  by_cases h : (d.piece i).graph.Used (x,k)
  · exact Or.inl ⟨_,_,h,rfl⟩
  obtain ⟨t,e⟩ := ((d.piece i).used _).mp h
  exact Or.inr ⟨⟨i,t⟩,congrArg (liftDart (d.atV i)) e⟩

def graph (d : Fabric X T) : Graph d.Pt where
  mate := d.mate
  flip := by
    intro p
    rcases d.cases_dart p with ⟨i,q,u,rfl⟩|⟨x,rfl⟩
    · have t := ((d.piece i).graph.used_mate q).mpr u
      rw [d.normal i q u,d.normal i ((d.piece i).mate q) t]
      exact congrArg (liftDart (d.atV i)) ((d.piece i).graph.flip q)
    rw [move,move,d.flip]

theorem view (d : Fabric X T) (i : I) : View (d.piece i).graph d.graph (d.atV i) :=
  ⟨d.inj _,d.normal i⟩

@[simp] theorem travel (d : Fabric X T) (x : Sigma T) :
    d.graph.mate (d.socket x) = d.socket (d.peer x) := d.move _

theorem oldUsed (d : Fabric X T) (i : I) (p : Dart (X i)) :
    (d.piece i).graph.Used ((d.piece i).old p) := by
  by_contra bad
  obtain ⟨t,e⟩ := ((d.piece i).used _).mp bad
  cases e

theorem terminal (d : Fabric X T) (i : I) (t : T i) (b : Bool) :
    d.graph.mate (d.tip ⟨i,t⟩,if b then 1 else 0) =
      liftDart (d.old i) ((d.piece i).edge t b) := by
  have h : (d.piece i).graph.Used ((d.piece i).endAt t b) := by
    change (d.piece i).mate ((d.piece i).endAt t b) ≠ _
    rw [Seat.entry]
    simp [Seat.old,Seat.endAt]
  exact (d.normal i _ h).trans (congrArg (liftDart (d.atV i)) (Seat.entry _ _ _))

#print axioms graph
#print axioms terminal

end Fabric

end
end SCG.Graph
