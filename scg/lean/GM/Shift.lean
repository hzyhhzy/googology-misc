import GM.InkMotion

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open SCG.Incidence

/-- The root keeps its numbering. A leg uses the inverse permutation on
positions and the same permutation on the ordered list of their ends. -/
structure Shift (x y : LargeCore p) (φ : x.index → y.index) where
  order : Option x.index → Spin
  root : order none = 1
  inj : Function.Injective φ
  branch : ℕ → Set ℕ
  support : ∀ ⦃a⦄, a ∈ x.joints → branch a ⊆ y.joints
  separate : ∀ ⦃a b⦄, a ∈ x.joints → b ∈ x.joints → a ≠ b → Disjoint (branch a) (branch b)
  connect : ∀ ⦃a⦄, a ∈ x.joints → Joined (y.throughFree (Set.range φ)) (branch a)
  atPosition : ∀ i k, y.socket (Option.map φ i) ((order i).symm k) ∈ branch (x.socket i k)

namespace Shift
variable {φ : x.index → y.index} (l : Shift x y φ)

def net (e : x.Cable) : Set y.Cable := {d | e ∈ x.core.wire ∧ y.idCable d ∈ l.branch (x.idCable e)}

theorem atPort (i k) :
    y.cable (Option.map φ i,(l.order i).symm k) ∈ l.net (x.cable (i,k)) :=
  ⟨x.cable_active _,l.atPosition _ _⟩

theorem align (i) :
    (Spin.spin (l.order i) (x.plan.map.idx i)).Align (y.plan.map.idx (Option.map φ i)) l.net := by
  intro e d b c h
  let k : Slot := ⟨_,((x.plan.map.idx _).lt b).trans_le (x.plan.map.limit i)⟩
  have u : x.cable (i,k) = e := RegionMap.only (x.described _) ⟨b,rfl⟩
  have w : x.host.width (x.plan.map.block i) = 3 := by
    cases i with
    | none => exact x.level
    | some j => exact x.child_level j
  have v : y.cable (Option.map φ i,(l.order i).symm k) = d :=
    RegionMap.only (y.described _) ⟨c,h.symm.trans (Spin.pos_val _ w k)⟩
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
    exact ⟨_,l.atPort (some i) k,cable_pin.mpr ⟨(l.order (some i)).symm k,rfl⟩⟩

theorem related (a : Shift x y φ)
    (r : ∀ i, CutNode.rel (Ink.turn (a.order (some i)) (x.plan.child i)) (y.plan.child (φ i))) :
    relates x y := by
  refine ⟨φ,a.model,?_,fun i => Spin.spin (a.order (some i)) (x.plan.map.leg i),
    y.plan.map.leg,fun i => a.align (some i),r⟩
  have g := a.align none
  rw [a.root,Spin.spin_one] at g
  exact g

#print axioms related
end Shift

end
end SCG.GMT
