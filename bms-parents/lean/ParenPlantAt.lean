import ParenKeepSeed
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def plantAt (a : Nat) : Nat → Table h → Table h
  | 0,P => P
  | k+1,P => plantAt a k (P.separate a (k+1) (P.fenceEnd a (k+1)))

def seedPass : Nat → Table h → Table h
  | 0,P => P
  | a+1,P => seedPass a (plantAt (a+1) (P.incoming (a+1)-1) P)

def seed (P : Table h) := seedPass (P.n-1) P

def surplus (P : Table h) : Nat → Nat
  | 0 => 0
  | a+1 => P.surplus a+(P.incoming (a+1)-1)

def Sown (P : Table h) (a : Nat) :=
  ∀ ⦃i⦄, a<i → i≤P.n → Seeded P i

theorem Fence.plant (w : Fence P Q a t l) (v : Sown P a) (e : P.incoming a=t+1) :
    Sown Q a := by
  intro i ai n
  rw [w.len] at n
  rcases Nat.eq_or_lt_of_le (by omega : a+1≤i) with b|b
  · subst i;exact w.fresh e
  rw [show i=i-1+1 by omega]
  exact w.keepSeed (by omega) (v (by omega) (by omega))

theorem surplus_congr (e : ∀ ⦃i⦄, 0<i → i≤a → P.incoming i=Q.incoming i) :
    P.surplus a=Q.surplus a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [surplus,surplus,e (by omega : 0<a+1) (Nat.le_refl _),ih (fun _ h l => e h (by omega))]

theorem surplus_le (P : Table h) (a : Nat) : P.surplus a≤a*(h-1) := by
  induction a with
  | zero => rw [surplus];omega
  | succ a ih =>
    rw [surplus,Nat.succ_mul];have := P.incoming_le (a+1);omega

variable [R : Rank h]

theorem plantAt_spec (v : Sown P a) (mp : P.Marked) (ha : 0<a) (k : Nat)
    (height : P.incoming a-1=k) :
    let Q := plantAt a k P
    Q.Marked ∧ P ≈ʳ Q ∧ Q.n=P.n+k ∧ Sown Q (a-1) ∧
      ∀ ⦃i⦄, 0<i → i<a → Q.incoming i=P.incoming i := by
  induction k generalizing P with
  | zero =>
    rw [plantAt]
    refine ⟨mp,.refl _,rfl,?_,fun _ _ _ => rfl⟩
    intro i ai n
    rcases Nat.eq_or_lt_of_le (by omega : a≤i) with e|e
    · subst i;left
      intro x r _ _ h hit
      have := incoming_hi ha (by omega) hit;omega
    exact v e n
  | succ k ih =>
    have max : P.incoming a=(k+1)+1 := by omega
    have w := (Dock.find mp ha (Nat.succ_pos k) (Nat.le_of_eq max.symm)).run
    obtain ⟨m,e,n,u,f⟩ := ih (w.plant v max) w.marked (by rw [w.down];omega)
    rw [plantAt]
    exact ⟨m,w.rank.trans e,by rw [n,w.len];omega,u,fun i h l => (f h l).trans (w.earlierHeight h l)⟩

end BM.Table
