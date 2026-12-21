import ParenPerimeter
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem LocalBlock.copy (w : LocalBlock P i t) (e : P.take t=Q.take t) :
    LocalBlock Q i t := by
  have n := w.le
  have k : t≤Q.n := by
    have l := congrArg Table.n e;rw [take_n,take_n] at l;omega
  have f ⦃y⦄ (y0 : y≤t) (r : Nat) : P.p y r=Q.p y r := common_initial e y0 r
  refine ⟨w.pos,w.base,k,?_,?_,?_,by intro g;rw [←e];exact w.screen g⟩
  · intro x a b;rw [←f b];exact w.line a b
  · intro x a b
    have h := w.first a b
    unfold Nearby at h ⊢
    rw [←f b,←f b]
    exact h.same (fun _ _ l => (f (Nat.le_trans l (Nat.le_trans (P.le _ _) b)) _).symm)
  intro x y r iy yx xt hr g d
  rw [←f xt] at g ⊢
  rw [←f (by omega : y≤t)]
  exact w.high iy yx xt hr g (d.same (fun _ _ l => f (Nat.le_trans l xt) _))

def AllowedZone (P Q : Table h) (a b p q i t : Nat) :=
  ∀ ⦃d⦄, a<d → Forbidden P i t d →
    Perimeter Q a q i ∨ (b≤d ∨ p≤d) ∧ Admissible Q i a q (q+(d-p))

def EndInside (P : Table h) (i t a q : Nat) :=
  ∀ ⦃s u l⦄, t≤u → Incident P i s u l → a<l → l≤q → Interior P i u l

def EndAfter (P Q : Table h) (a b p q i t : Nat) :=
  ∀ ⦃s d u v⦄, Echo P Q a b p q i t s d u v → t≤u → u<q →
    StableRoot P Q a b p q i ∧ (∀ ⦃x⦄, u<x → a<x → x≤q → Calm Q i x)

namespace History
variable (w : History P Q a b p q i t)
include w

theorem upstream (v : Provenance P Q a q) (o : (P.take a).Ordinary) (z : Bed P i t)
    (az : AllowedZone P Q a b p q i t) (mid : EndInside Q i t a q)
    (after : EndAfter P Q a b p q i t) : Bed Q i t := by
  have n : P.take t=Q.take t :=
    take_same _ z.le (Nat.le_trans w.before (Nat.le_trans w.aq w.ge))
      (fun _ h => w.past (Nat.le_trans h w.before))
  refine ⟨z.toLocalBlock.copy n,w.retain (Nat.le_refl _) w.before w.root,
    .ofChecks (w.stem z.watch) ?_ (w.check z.watch o mid after)⟩
  intro h
  obtain ⟨l,g⟩ := z.watch.zone (fun c => h (w.quiet (Nat.succ_pos 0) c))
  rcases Nat.lt_or_ge a l with e|e
  · exact w.finishZone w.ia w.before g e (az e g)
  exact ⟨l,w.preserve v z.pos g e⟩

end History

theorem EndInside.ordinary (o : (Q.take q).Ordinary) : EndInside Q i t a q := by
  intro s u l _ c _ lq
  apply Calm.interior
  intro x _ xl
  have n : x≤(Q.take q).n := by rw [take_n];have := c.right.le;omega
  exact (o.calm n _).pre (Q.take_pre _) n

end BM.Table
