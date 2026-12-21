import ParenCommonTree
/-!
A comparison candidate is a virtual tree over the drop of P.
Retarget before transporting a descent to a larger background.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

structure Trunk (X : Table h) (n u m : Nat) : Prop where
  mx : X.Marked
  pos : 0<u
  high : 1<m
  lt : u<n
  start : n≤X.n
  head : X.p n 1=u
  inner : ∀ ⦃i⦄, n<i → i≤X.n → n≤X.p i 1
  only : ∀ ⦃i r⦄, n≤i → i≤X.n → 0<r → X.p i r<n → Safe u m r (X.p i r)
  kind : (X.top=m ∧ X.root=u) ∨ (X.top=1 ∧ X.root=n)

theorem Trunk.live (w : Trunk X n u m) : X.Live := by
  have := w.kind;have := w.high;unfold Live;omega

structure Ballot (P X : Table h) (m t u : Nat) : Prop extends Route P m t u where
  band : Band X P.n t m
  fix : X.take (P.n-1)=P.drop
  head : X.p P.n 1=t
  inner : ∀ ⦃i⦄, P.n<i → i≤X.n → P.n≤X.p i 1
  kind : (X.top=m ∧ X.root=t) ∨ (X.top=1 ∧ X.root=P.n)

structure Candidate (P X : Table h) (m t u : Nat) : Prop extends Ballot P X m t u where
  fair : Fair X P.n t m

namespace Ballot
theorem live (w : Ballot P X m t u) : X.Live := by
  have := w.kind;have := w.high;unfold Live;omega

theorem old (w : Ballot P X m t u) (hi : i<P.n) (r : Nat) : X.p i r=P.p i r :=
  common_initial w.fix (by omega) r

theorem target (w : Ballot P X m t u) : Target X P.n t m u :=
  ⟨w.band,w.length,w.link.same fun _ _ e => w.old (Nat.lt_of_le_of_lt e w.length) _⟩

theorem trunk (w : Ballot P X m t u) : Trunk (X.repin P.n t u) P.n u m := by
  have z := w.target
  have tn := z.before
  refine ⟨z.mark,w.up,w.high,w.length,z.start,?_,?_,?_,?_⟩
  · rw [X.repin_new w.pos w.length (Nat.le_refl _) (by omega),w.head,redirect,if_pos rfl]
  · intro x dx xn
    have e := w.inner dx xn
    rw [X.repin_new w.pos w.length (Nat.le_of_lt dx) (by omega),redirect,if_neg (by omega)]
    exact e
  · intro x r dx xn hr l
    rw [X.repin_new w.pos w.length dx hr] at l ⊢
    have f := w.band.outer dx xn hr
    have := w.tu
    have a := w.pos
    unfold redirect at l ⊢
    split at l
    · have g := f (by omega)
      unfold Safe at *
      split <;> omega
    have g := f l
    unfold Safe at *
    split <;> omega
  rw [z.top w.live,z.cut w.live]
  rcases w.kind with ⟨p,q⟩|⟨p,q⟩
  · rw [q,redirect,if_pos rfl];exact .inl ⟨p,rfl⟩
  rw [q,redirect,if_neg (by omega : P.n≠t)];exact .inr ⟨p,rfl⟩

theorem actual (w : Ballot P X m t u) : (X.repin P.n t u).take (P.n-1)=P.drop := by
  rw [←w.fix]
  exact take_same _ (by rw [repin_n];have := w.band.start;omega)
    (by have := w.band.start;omega) (fun _ hi => X.repin_old _ _ (by have := w.length;omega))

theorem reaches [R : Rank h] (w : Ballot P X m t u) (q : Candidate P Y m t u)
    (big : ¬X ≺ₗ Y) : Desc (X.repin P.n t u) (Y.repin P.n t u) :=
  Target.reaches w.band q.fair q.target big (w.fix.trans q.fix.symm)
end Ballot

def single (P : Table h) (m t : Nat) := P.drop.bud t m

theorem Route.small (w : Route P m t u) : Bud P.drop t m := by
  have h := w.length
  have l := w.tu
  have f := w.mp.mono (Nat.le_refl _) w.toT (by have := w.high;omega : 1≤m-1)
  exact ⟨w.ord.take _,w.pos,w.row,w.height,
    (w.ord.forest (Nat.le_refl _) f (by rw [drop_n];omega) (by rw [drop_n];omega)).cut
      (P.take_pre _) (Nat.le_refl _)⟩

theorem Route.unit (w : Route P m t u) : Candidate P (P.single m t) m t u := by
  have s := w.small
  have e : P.drop.n+1=P.n := by rw [drop_n];have := w.length;omega
  have f := s.fair (w.good.take _)
  rw [e] at f
  unfold single
  refine ⟨⟨w,f.toBand,?_,?_,?_,.inl ⟨s.top,s.root⟩⟩,f⟩
  · have q := (P.drop.bud_pre t m).take_eq
    rw [drop_n] at q;exact q
  · have q := s.hit (by omega : 0<1) w.row
    rw [e] at q;exact q
  intro y l a;rw [bud_n,e] at a;omega

end BM.Table
