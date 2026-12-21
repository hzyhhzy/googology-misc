import ParenParallelWatch
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The conditions internal to one private interval, including its
root. They depend only on the prefix through its last column. -/
structure LocalBlock (P : Table h) (i t : Nat) : Prop where
  pos : 0<i
  base : i≤t
  le : t≤P.n
  line : ∀ ⦃x⦄, i<x → x≤t → i≤P.p x 1
  first : ∀ ⦃x⦄, i<x → x≤t → Nearby P x 1
  high : ∀ ⦃x y r⦄, i≤y → y<x → x≤t → 1<r → P.p x r<y →
    Chain P (r-1) x y → P.p x r≤P.p y r
  screen : Screen P i t

structure Bed (P : Table h) (i t : Nat) : Prop extends LocalBlock P i t where
  wall : Wall P i t
  watch : Watch P i t

theorem Screen.later (sc : Screen P i t) (ij : i≤j) : Screen P j t := by
  intro h
  obtain ⟨o,b⟩ := sc (by omega)
  refine ⟨o.raise ij,?_⟩
  rcases b with ⟨l,_,ord⟩|⟨r,hr,hp,he,u⟩
  · exact Fits.screen (.inl rfl) (.refl _) l (ord.raise ij)
  exact .inr ⟨r,hr,hp,Nat.lt_of_lt_of_le he ij,u.raise ij⟩

theorem LocalBlock.single (hi : 0<i) (n : i≤P.n) : LocalBlock P i i :=
  ⟨hi,Nat.le_refl _,n,fun _ l h => False.elim (by omega),fun _ l h => False.elim (by omega),
    fun _ _ _ a b c => False.elim (by omega),fun e => False.elim (by omega)⟩

theorem Bed.single (hi : 0<i) (n : i≤P.n) (w : Watch P i i) : Bed P i i :=
  ⟨.single hi n,.start P n,w⟩

theorem Bed.noUse (b : Bed P i t) (m : P.Marked) (ij : i<j) (jt : j≤t) :
    Capped P j 0 t := by
  intro x r tx n hr h
  have := b.wall.limit m tx n hr (by omega)
  omega

theorem Bed.watchAt (b : Bed P i t) (m : P.Marked) (ij : i≤j) (jt : j≤t) :
    Watch P j t := by
  rcases Nat.eq_or_lt_of_le ij with e|l
  · rw [←e];exact b.watch
  have c := b.noUse m l jt
  exact .free (fun _ _ u v r => c u v (by omega))

/-- A cut between complete intervals. -/
def ClearAt (f : Nat → Nat) (p : Nat) := ∀ ⦃i⦄, 0<i → i≤p → f i≤p

def Start (f : Nat → Nat) (i : Nat) := ClearAt f (i-1)

def Uniform (f : Nat → Nat) (i t : Nat) := ∀ ⦃j⦄, i≤j → j≤t → f j=t

def Housed (P : Table h) (f : Nat → Nat) (j : Nat) :=
  ∃ i t, i≤j ∧ j≤t ∧ Bed P i t ∧ Uniform f i t

end BM.Table
