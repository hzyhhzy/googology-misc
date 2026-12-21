import ParenPruneState
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure RepairGap (P U Q : Table h) (x j b p l : Nat) (f : Nat → Nat) : Prop
    extends FreeCrack P x j b f where
  bx : b<x
  seg : Segment P b x p l
  aim : Aimed P U b 1 (P.p x 1) p
  out : Slot U Q j h (b-1) j

namespace RepairGap
variable (w : RepairGap P U Q x j b p l f)
include w

theorem mq : Q.Marked := w.out.shortMark w.aim.mq

theorem jb : j<b := w.firstCut.1

theorem bp : b≤p := w.aim.left

theorem px : p<x := w.seg.gt

theorem bound : j+1≤Q.n := by have := w.aim.ge;have := w.out.size;have := w.jb;omega

theorem remaining (hu : 0≤u) (n : j+1+u≤Q.n) (hr : 0<r) :
    Link j h (b-1) j r (U.p (b+u) r) (Q.p (j+1+u) r) := by
  have e := w.jb
  have h := w.out.tail (by omega : 0<1+u) (by omega) r hr
  rw [show b-1+(1+u)=b+u by omega,←Nat.add_assoc] at h
  exact h

theorem hit : Q.p (j+1) 1=P.p x 1 := by
  rw [w.out.first (by have := w.aim.ge;have := w.jb;omega),
    Nat.sub_add_cancel (by have := w.jb;omega : 1≤b),w.aim.toU]

theorem high (hr : 1<r) : Q.p (j+1) r=0 := by
  have c := w.remaining (Nat.zero_le 0) w.bound (by omega : 0<r)
  have g := w.aim.clear r hr
  exact (c.same (by simpa only [Nat.add_zero,g] using Nat.zero_le (b-1))).1.symm.trans g

theorem fringe : Fringe P Q j b p (j+1) := by
  have z := w.jb;have g := w.bp
  have s := w.out.size;have n := w.aim.size
  refine ⟨⟨Port.coordinate z (by omega) (by omega),w.aim.le,w.bound,by omega,?_⟩,
    z,by omega,by omega,w.mp,w.mq,?_⟩
  · intro u r hu h hr
    have e := w.remaining (Nat.zero_le u) h hr
    rcases w.aim.tail hu (by omega) r hr with ⟨d,t⟩|⟨v,hv,l,r0⟩
    · have := t.le
      rcases e with ⟨f,k⟩|⟨v,hv,l,r0⟩
      · exact .inl ⟨d.trans f,by have := k.le;omega⟩
      exact .inr (.inl ⟨by omega,by omega,g,by omega⟩)
    rcases e with ⟨f,k⟩|⟨y,hy,k,t⟩
    · have := k.le;omega
    exact .inr (.inr ⟨v,hv,l,by omega⟩)
  intro i hi r
  rw [w.aim.past (by omega : i<b),common_initial w.out.common hi]

theorem capped : Capped Q (j+1) 1 (j+1) := by
  have := w.jb;have := w.out.size
  intro y r l n hr hit
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have e := w.remaining (Nat.zero_le u) n (by omega : 0<r)
  rcases e with ⟨f,k⟩|⟨y,hy,k,t⟩
  · have := k.le;omega
  rcases w.aim.tail (by omega : 0<u) (by omega) r (by omega) with ⟨a,v⟩|⟨m,hm,g,z⟩
  · have := v.limit (by omega) (by omega);omega
  omega

theorem prov : Provenance P Q j (j+1) := by
  constructor
  · intro y l m
    rw [show y=j+1 by omega,w.hit]
    exact fun _ _ => (Seen.of_gt (by have := w.edge;omega : j<x) w.le).edge
  intro y r l m hr
  rw [show y=j+1 by omega,w.high hr];omega

end RepairGap

end BM.Table
