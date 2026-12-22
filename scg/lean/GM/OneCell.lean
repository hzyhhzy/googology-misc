import GM.CablePaths
import SCGDisplay

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open SCG.Incidence Cubic
namespace Lift
variable {i : x.index} {σ : Spin} {L : Slot → Set (Option x.index)}
  {l : Link x.graph (some i) none σ L} {a b : x.Cable}

abbrev side (x : LargeCore p) (i : x.index) :=
  zoneOf x.parent.side x.plan.tag i

def cell (x : LargeCore p) (i : x.index) :
    SCG.Incidence.Group (x.host.circuit (side x i)) Unit where
  site _ := ()
  outer := x.host.border (side x i)
  inside := fun _ h => border_wire h
  support h := h
  diff _ _ _ _ n := (n rfl).elim

def same (x : LargeCore p) (i : x.index) (z : Unit) :
    Model ((cell x i).cell z) (x.plan.map.base.cell i) id where
  point h := h.1
  inj := Set.injOn_id _
  net e := {a | e ∈ ((cell x i).cell z).wire ∧ a = e}
  lives := by
    rintro e _ ⟨w,rfl⟩
    refine ⟨w,?_⟩
    obtain ⟨y,t,g⟩ := w
    exact ⟨_,t.1,g⟩
  apart h k := h.2.symm.trans k.2
  joined := by
    intro e b
    simp only [b,true_and]
    exact Joined.single _
  atPin h k := ⟨_,⟨⟨_,h,k⟩,rfl⟩,k⟩

theorem lift_one (m : Model (cell x i).core x.core (fun _ => i))
    (u : ∀ e ∈ x.host.border (side x i), e ∈ m.net e) :
    ∃ f, ∃ a : Model (x.host.circuit (side x i)) (x.host.circuit x.parent.side) f,
      ∀ ⦃e g⦄, g ∈ m.net e → g ∈ a.net e := by
  have e (z : Unit) (b : x.Cable) (h : b ∈ x.host.border (side x i)) :
      b ∈ (same x i z).net b := by
    obtain ⟨v,w,k⟩ := border_wire h
    exact ⟨⟨v,⟨w,Subsingleton.elim _ _⟩,k⟩,rfl⟩
  let q : Fitting (cell x i) x.plan.map.base (fun _ => i) := {
    main := m
    place _ := id
    part := same x i
    narrow := group_narrow x.plan.map.small
    pass := group_pass x.plan.map.joined
    source z b h := ⟨_,u _ h.1,e z b h.1⟩
    target z b h := ⟨_,u _ (pin_iff.mp h),e z b (pin_iff.mp h)⟩
  }
  exact ⟨_,q.glue,fun _ _ h => q.carries h⟩

theorem edges (x : LargeCore p) : Link.Edges x.graph x.cable := by
  constructor
  rintro ⟨u,j⟩ ⟨v,k⟩
  have h := socket_eq (x := x) (i := u) (k := v) (a := j) (b := k)
  unfold socket at h
  rwa [x.idCable.injective.eq_iff] at h

theorem border (b : a ∈ x.host.border (side x i)) :
    ∃ k, x.cable (some i,k) = a :=
  cable_pin.mp (pin_iff.mpr b)

#print axioms lift_one

end Lift

end
end SCG.GMT
