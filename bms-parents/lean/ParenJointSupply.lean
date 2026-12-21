import ParenRecallPrefix
/-!
Supply the entire weak prefix from a station. Low rows are
covered by the original positions. The high rows come from
a copy of E in which u is placed at the current station.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure LowCover (P Q : Table h) (i m : Nat) (f : Nat → Nat) : Prop where
  zero : f 0=0
  bound : f i≤Q.n
  mono : ∀ ⦃x y⦄, x<y → y≤i → f x<f y
  edge : ∀ ⦃x r⦄, x≤i → 0<r → (x=i → r<m) → Chain Q r (f x) (f (P.p x r))

theorem Emb.lowCover (w : Emb P X f) (hi : i≤P.n)
    (len : f i≤Q.n) (old : ∀ ⦃x r⦄, x<f i ∨ x=f i ∧ r<m → Q.p x r=X.p x r) :
    LowCover P Q i m f := by
  refine ⟨w.zero,len,fun _ _ e l => w.mono e (Nat.le_trans l hi),?_⟩
  intro x r xi hr h
  apply (w.edge (Nat.le_trans xi hi) r hr).same
  intro y _ hy
  apply old
  rcases Nat.eq_or_lt_of_le xi with e|l
  · subst x;omega
  exact .inl (Nat.lt_of_le_of_lt hy (w.mono l hi))

namespace LowCover
theorem full (w : LowCover P Q i m f) (hi : i≤P.n)
    (strong : ∀ r, m≤r → Chain Q r (f i) (f (P.p i r))) :
    Emb (P.take i) Q f := by
  have n : (P.take i).n=i := Nat.min_eq_left hi
  refine ⟨w.zero,by rw [n];exact w.bound,fun l e => w.mono l (by omega),?_⟩
  intro x hx r hr
  rw [n] at hx;rw [P.take_p hx]
  by_cases a : x=i ∧ m≤r
  · rw [a.1];exact strong r a.2
  exact w.edge hx hr (by omega)

theorem cap (w : LowCover P Q i m f) (c : Crown P i m t) (e : Chain Q m (f i) (f t)) :
    Emb (P.capAt i m t) Q f := by
  refine ⟨w.zero,by rw [c.n];exact w.bound,fun l h => w.mono l (by rw [c.n] at h;exact h),?_⟩
  intro x hx r hr
  rw [c.n] at hx
  rcases Nat.eq_or_lt_of_le hx with eq|lt
  · subst x
    rcases Nat.lt_trichotomy r m with a|a|a
    · rw [c.beforeRow a];exact w.edge hx hr (fun _ => a)
    · subst r;rw [c.hit];exact e
    rw [c.above a,w.zero];exact .zero _ _ _
  rw [c.prior lt];exact w.edge hx hr (by omega)
end LowCover

theorem Route.supply [R : Rank h] (w : Route P m t u) (y : P.Station m u i) (ui : u<i)
    (left : LowCover P Q i m f) (right : Emb P.drop Q g)
    (same : ∀ x, x<u → f x=g x) (hit : g u=f i) : Provision P Q i m f := by
  have un := w.length
  have hu : u≤P.drop.n := by rw [drop_n];omega
  rcases Nat.eq_or_lt_of_le w.tu with e|l
  · subst t
    apply w.provision y ui _ right same hit
    apply left.full y.2.1.le
    intro r hr
    rw [w.same y ui r (by have := w.high;omega),same _ (P.lt w.up r),←hit,←P.drop_p un]
    exact right.hit hu _
  have c : Crown P i m t := ⟨w.mp,w.pos,by omega,y.2.1.le,w.row,w.height,w.fromT y⟩
  refine ⟨w.good.standard,by omega,y.2.1.le,w.row,.inr ⟨t,c,w.weak y ui,left.cap c ?_⟩⟩
  rw [←hit,same _ l]
  exact right.path hu (w.link.cut (P.take_pre _) hu)

end BM.Table
