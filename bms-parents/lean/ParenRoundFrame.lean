import ParenRoundSite
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- The first period is intact through the low rows of l. -/
structure RoundFrame (P Q V : Table h) (m t u k α i j d l : Nat) (f : Nat → Nat) : Prop
    extends RoundSite P Q m t u k α i j d l f where
  mv : V.Marked
  endAt : l+k≤V.n
  read : ∀ ⦃x r⦄, x<l+k ∨ x=l+k ∧ r<m → V.p x r=Q.p x r
  det : Detached V (f i) m (d+k-1)

theorem RoundSite.frame (w : RoundSite P Q m t u k α i j d l f)
    (b : Waiting (Q.capAt (l+k) m (f u)) U V 0) :
    RoundFrame P Q V m t u k α i j d l f ∧ Stand Q U V (f u) (l+k) m := by
  have c := w.cap
  have st := b.toStand
  rw [c.top,c.root,pump_zero,c.n] at st
  have det : Detached (Q.capAt (l+k) m (f u)) (f i) (Q.capAt (l+k) m (f u)).top (d+k-1) := by rw [c.top];exact w.free
  have g := b.detached (by rw [c.root];exact w.stay)
    (by rw [c.n];have := w.di;have := w.dl;omega) det
  rw [c.top] at g
  have y : ∀ ⦃x r⦄, x<l+k ∨ x=l+k ∧ r<m → V.p x r=Q.p x r := by
    intro x r hx
    rw [b.read (by rw [c.n,c.top];exact hx :
      x<(Q.capAt (l+k) m (f u)).n ∨ x=(Q.capAt (l+k) m (f u)).n ∧
      r<(Q.capAt (l+k) m (f u)).top)]
    rcases hx with e|⟨rfl,h⟩
    · exact c.prior e _
    exact c.beforeRow h
  exact ⟨⟨w,b.mv,st.bn,y,g⟩,st.le,st.slide,b.mv,y⟩

namespace RoundFrame
variable (w : RoundFrame P Q V m t u k α i j d l f)
include w

theorem returnLow (hr : r<m) : Chain V r (l+k) (f i) :=
  (w.low hr).same fun _ _ hi => w.read (by omega)

theorem connect : Chain V 1 (l+k) (d+k-1+1) := by
  have a := w.startAt
  have e := w.di
  rw [Nat.sub_add_cancel (by omega : 1≤d+k)]
  apply a.same
  intro x _ hx
  rcases Nat.eq_or_lt_of_le hx with rfl|lt
  · rw [w.read (.inr ⟨rfl,w.high⟩),w.cap.beforeRow w.high]
  rw [w.read (.inl lt),w.cap.prior lt]

theorem joinStand (a : Stand Q X A (f u) (f i) m) (b : Stand Q X V (f u) (l+k) m) :
    Slide A V (f i) (l+k-f i) m :=
  a.link b (by have := w.di;have := w.dl;omega) (fun _ hr => w.returnLow hr)

variable [R : Rank h]
theorem spare (a : Stand Q X A (f u) (f i) m) (eq : X.p (f u) m=Q.p (f u) m)
    (s : Stored V (d+k-1) B) (im : Image A B (f i) m g) :
    Spare V A (f i) m (d+k-1) := by
  have di := w.di
  have dl := w.dl
  have p := w.anchor
  have u0 := w.stay
  have h := w.high
  apply Spare.image s w.det w.mv a.mv _ _ im
  · intro x r hx
    unfold Safe at hx
    rw [a.atPoint (by omega : x<f i ∨ x=f i ∧ r<m),w.read (.inl (by omega))]
  rw [w.read (.inl (by omega : f i<l+k))]
  exact a.bridge eq (w.bridge w.leg.src w.near)

end RoundFrame
end BM.Table
