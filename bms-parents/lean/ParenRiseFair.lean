import ParenRiseMatch
/-!
The first rise supplies a relatively ordered starting
point for the scan to the lowered return.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Crown.earlier (w : Crown P x m t) (l : i<x) :
    (P.capAt x m t).take i=P.take i :=
  take_same _ (by rw [w.n];omega) (by have := w.le;omega)
    (fun _ hi => w.prior (Nat.lt_of_le_of_lt hi l))

theorem Crown.oldPair (w : Crown P x m t) (p : (P.capAt x m t).Pair r a b) (h : b<x) :
    P.Pair r a b := by
  have f := p.eq
  rw [w.prior h,w.prior (Nat.lt_trans p.lt h)] at f
  exact ⟨p.row,p.pos,p.lt,Nat.le_trans (Nat.le_of_lt h) w.le,
    p.path.same (fun _ _ hi => (w.prior (Nat.lt_of_le_of_lt hi h) _).symm),f⟩

theorem Launch.fair (w : Launch P n t m x) : Fair (P.capAt x m t) n t m := by
  have c := w.crown
  refine ⟨w.bloom.band,by rw [c.earlier (by have := w.lo;have := w.before;omega)];exact w.frozen,?_⟩
  intro r a b hn ok p
  have h := p.le
  rw [c.n] at h
  rcases Nat.eq_or_lt_of_le h with e|l
  · subst b;exact w.lead ok p
  have f := c.oldPair p l
  have ab := p.lt
  have g := w.order hn ok f
  constructor
  · intro s hs prev
    rw [c.prior l,c.prior (by omega : a<x)]
    apply g.lead _ hs
    intro j hj hj'
    rw [←c.prior l,←c.prior (by omega : a<x)]
    exact prev _ hj hj'
  intro tie d hd hu st mt s hs er
  rw [c.n] at hu
  have o : P.Tie r a b := fun j hj => by
    rw [←c.prior l,←c.prior (by omega : a<x)];exact tie _ hj
  have u : P.Stream b d := fun j hj hj' => by
    rw [←c.underCap (by omega : b+j≤x) w.high];exact st j hj hj'
  have v : P.Match a b d := fun j hj hj' k hk => by
    rw [←c.prior (by omega : b+j<x),←c.prior (by omega : a+j<x)]
    exact mt j hj hj' k hk
  rw [c.prior (by omega : a+d<x)]
  by_cases lt : b+d=x ∧ m≤s
  · rcases lt with ⟨rfl,le⟩
    rcases Nat.eq_or_lt_of_le le with e|g
    · subst s
      rw [c.hit]
      apply w.defeat ok f o hd hn u v
      intro j hj hj'
      rw [←c.beforeRow hj',←c.prior (by omega : a+d<b+d)]
      exact er _ hj hj'
    rw [c.above g];omega
  have cell : ∀ j, j≤s → (P.capAt x m t).p (b+d) j=P.p (b+d) j := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hu with e|g
    · rw [e];exact c.beforeRow (by omega)
    exact c.prior g _
  rw [cell _ (Nat.le_refl _)]
  apply g.next o _ hd (Nat.le_trans hu w.up) u v _ hs
  intro j hj hj'
  rw [←cell _ (by omega : j≤s),←c.prior (by omega : a+d<x)]
  exact er _ hj hj'

theorem Rise.strict (w : Rise P n t m x) : Diff P (P.capAt x m t) x m := by
  have c := w.crown
  refine ⟨by have := w.lt;omega,w.up,Nat.le_of_eq c.n.symm,
    fun _ hi _ => (c.prior hi _).symm,fun _ hi => (c.beforeRow hi).symm,?_⟩
  rw [w.cell,c.hit];exact P.lt w.pos _

end BM.Table
