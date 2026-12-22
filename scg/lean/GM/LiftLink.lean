import GM.OneCell
import GM.Twist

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

def net (l : Link x.graph (some i) none σ L) (a : x.Cable) : Set x.Cable :=
  {b | ∃ k, x.cable (some i,k) = a ∧ b ∈ l.wires x.cable k}

theorem at_cable (l : Link x.graph (some i) none σ L) (k : Slot) :
    net l (x.cable (some i,k)) = l.wires x.cable k := by
  ext z
  constructor
  · rintro ⟨j,u,h⟩
    rwa [x.cable_inj _ u] at h
  exact fun h => ⟨k,rfl,h⟩

theorem carries (l : Link x.graph (some i) none σ L) (k : Slot) :
    x.cable (some i,k) ∈ net l (x.cable (some i,k)) :=
  ⟨k,rfl,_,(l.ends (sound x) k).1,rfl⟩

def main (l : Link x.graph (some i) none σ L) :
    Model (cell x i).core x.core (fun _ => i) where
  point _ := Set.mem_univ _
  inj := fun _ _ _ _ _ => Subsingleton.elim _ _
  net := net l
  lives := by
    rintro _ _ ⟨k,rfl,d,_,rfl⟩
    exact ⟨(x.described (some i,k)).1,x.cable_active _⟩
  apart := by
    rintro _ _ b ⟨k,rfl,m⟩ ⟨j,rfl,n⟩
    rw [l.apart (Option.some_ne_none _) (edges x) m n]
  joined := by
    intro a h
    obtain ⟨k,rfl⟩ := border (x := x) (i := i) h
    rw [at_cable]
    apply l.joined (sound x) (edges x)
    rintro (_|v) p j u
    · exact ((l.each k).target p).elim
    refine ⟨v,⟨Set.mem_univ _,?_⟩,cable_pin.mpr ⟨j,rfl⟩,cable_pin.mpr ⟨u,rfl⟩⟩
    rintro ⟨z,_,e⟩
    change i = v at e
    subst v
    exact (l.each k).source p
  atPin := by
    intro _ a _ h
    obtain ⟨k,rfl⟩ := border (x := x) (i := i) h.1
    exact ⟨_,carries l k,cable_pin.mpr ⟨_,rfl⟩⟩

def leg (x : LargeCore p) (i : x.index) (σ : Spin) :=
  Spin.spin σ.symm (x.plan.map.leg i)

theorem position (x : LargeCore p) (i : x.index) (σ : Spin) (k : Slot) :
    (leg x i σ).port (x.cable (some i,k)) = (σ k).val := by
  change Spin.pos σ.symm (x.host.width (side x i))
    ((x.plan.map.idx (some i)).port (x.cable (some i,k))) = _
  rw [(x.described (some i,k)).2]
  exact Spin.pos_val σ.symm (x.child_level i) k

/-- Routing is local to each selected child. The numbering comes from
the endpoints of its own three channels. -/
theorem fits (a : paths x.graph (some i) none σ) :
    (leg x i σ).Fits x.parent.trace.num := by
  obtain ⟨L,l⟩ := a
  have c : ∀ e ∈ x.host.border (side x i), e ∈ (main l).net e := by
    intro e n
    obtain ⟨k,rfl⟩ := border n
    exact carries l k
  obtain ⟨f,m,b⟩ := lift_one (main l) c
  refine ⟨x.child_width i,f,m,?_⟩
  intro u z d h e
  obtain ⟨k,rfl⟩ := border (x := x) (i := i) d
  rw [position] at e
  have q : x.cable (none,σ k) = z :=
    RegionMap.only (x.described _) ⟨h,e.symm⟩
  rw [← q]
  exact b (show x.cable (none,σ k) ∈ net l (x.cable (some i,k)) from
    ⟨k,rfl,_,(l.ends (sound x) k).2,rfl⟩)

#print axioms fits

end Lift

end
end SCG.GMT
