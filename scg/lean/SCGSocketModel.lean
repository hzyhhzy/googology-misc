import SCGSocketID
import SCGJoinedLift

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
open Graph Incidence
namespace LargeCore
variable {p : ℕ} {x y z : LargeCore p}

def joints (x : LargeCore p) : Set ℕ := {u | ∃ i b, x.socket i b = u}

theorem joint (x : LargeCore p) (i b) : x.socket i b ∈ x.joints := ⟨i,b,rfl⟩

theorem joint_iff {u : ℕ} :
    u ∈ x.joints ↔ ∃ e ∈ x.core.wire, x.idCable e = u := by
  constructor
  · rintro ⟨i,k,rfl⟩
    exact ⟨_,x.cable_active (i,k),rfl⟩
  rintro ⟨_,h,rfl⟩
  obtain ⟨⟨i,k⟩,rfl⟩ := has_socket h
  exact ⟨i,k,rfl⟩

def throughFree (x : LargeCore p) (s : Set x.index) (u v : ℕ) : Prop :=
  ∃ i ∉ s, ∃ a b, x.socket (some i) a = u ∧ x.socket (some i) b = v

/-- Ordered matching of the three-ended edges. The marked external edge
is mapped to the corresponding external edge. -/
structure Layout (x y : LargeCore p) (φ : x.index → y.index) where
  inj : Function.Injective φ
  branch : ℕ → Set ℕ
  support : ∀ ⦃a⦄, a ∈ x.joints → branch a ⊆ y.joints
  separate : ∀ ⦃a b⦄, a ∈ x.joints → b ∈ x.joints → a ≠ b → Disjoint (branch a) (branch b)
  connect : ∀ ⦃a⦄, a ∈ x.joints → Joined (y.throughFree (Set.range φ)) (branch a)
  atPosition : ∀ i k, y.socket (Option.map φ i) k ∈ branch (x.socket i k)

namespace Layout
variable {φ : x.index → y.index} (l : Layout x y φ)

def net (e : x.Cable) : Set y.Cable := {d | e ∈ x.core.wire ∧ y.idCable d ∈ l.branch (x.idCable e)}

theorem atPort (i k) :
    y.cable (Option.map φ i,k) ∈ l.net (x.cable (i,k)) :=
  ⟨x.cable_active _,l.atPosition _ _⟩

theorem align (i) :
    (x.plan.map.idx i).Align (y.plan.map.idx (Option.map φ i)) l.net := by
  intro e d b c h
  let k : Slot := ⟨_,((x.plan.map.idx _).lt b).trans_le (x.plan.map.limit i)⟩
  have u : x.cable (i,k) = e := RegionMap.only (x.described _) ⟨b,rfl⟩
  have v : y.cable (Option.map φ i,k) = d := RegionMap.only (y.described _) ⟨c,h.symm⟩
  rw [← u,← v]
  exact l.atPort _ _

theorem maps {e : x.Cable} (h : e ∈ x.core.wire) : x.idCable e ∈ x.joints :=
  joint_iff.mpr ⟨_,h,rfl⟩

theorem connected {e : x.Cable} (h : e ∈ x.core.wire) :
    Joined (y.core.through (x.core.free y.core φ)) (l.net e) := by
  have a := l.connect (maps h)
  have r : l.net e = y.idCable ⁻¹' l.branch (x.idCable e) := by ext; simp [net,h]
  rw [r]
  apply a.pull y.idCable.injective
  · intro v k
    obtain ⟨d,_,g⟩ := joint_iff.mp (l.support (maps h) k)
    exact ⟨d,g⟩
  rintro d b ⟨i,m,q,t,f,g⟩
  refine ⟨i,⟨Set.mem_univ _,?_⟩,cable_pin.mpr ⟨q,y.idCable.injective f⟩,
    cable_pin.mpr ⟨t,y.idCable.injective g⟩⟩
  rintro ⟨j,_,rfl⟩
  exact m ⟨_,rfl⟩

def model : Model x.core y.core φ where
  point _ := Set.mem_univ _
  inj := l.inj.injOn
  net := l.net
  lives := by
    rintro a b ⟨h,k⟩
    obtain ⟨_,u,v⟩ := joint_iff.mp (l.support (maps h) k)
    exact ⟨h,y.idCable.injective v ▸ u⟩
  apart := by
    rintro a b d ⟨m,k⟩ ⟨n,r⟩
    by_contra e
    exact Set.disjoint_left.mp (l.separate (maps m) (maps n) (x.idCable.injective.ne e)) k r
  joined h := l.connected h
  atPin := by
    intro i e _ h
    obtain ⟨k,rfl⟩ := cable_pin.mp h
    exact ⟨_,l.atPort (some i) k,cable_pin.mpr ⟨k,rfl⟩⟩

theorem related (a : Layout x y φ) (r : ∀ i, CutNode.rel (x.plan.child i) (y.plan.child (φ i))) :
    relates x y :=
  of_exact_order _ _ _ a.model (a.align none) (fun i => a.align (some i)) r

#print axioms related
end Layout

end LargeCore

end
end SCG.Upper
