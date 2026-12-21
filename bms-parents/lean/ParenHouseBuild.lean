import ParenHouse
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Tended.build (m : P.Marked) (out : ∀ i, P.n<i → f i=i)
    (all : ∀ ⦃i⦄, 0<i → i≤P.n → Housed P f i) : Tended P f := by
  have get ⦃i j⦄ (hi : 0<i) (l : i<j) (e : j≤f i) := (all hi (by
    by_cases d : P.n<i
    · rw [out _ d] at e;omega
    omega)).atEnd
  have w (i : Nat) (hi : 0<i) (n : i≤P.n) : i≤f i := by
    obtain ⟨_,_,v,_⟩ := (all hi n).atEnd;exact v
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · intro i hi n
    obtain ⟨a,l,r,b,_⟩ := (all hi n).atEnd
    exact b.wall.mono l r
  · intro i j hi ij n
    rcases Nat.eq_or_lt_of_le ij with e|l
    · rw [e];exact Nat.le_refl _
    rcases Nat.lt_or_ge (f i) j with d|d
    · exact Nat.le_trans (Nat.le_of_lt d) (w _ (by omega) n)
    obtain ⟨a,k,_,_,u⟩ := get hi l d
    exact Nat.le_of_eq (u (by omega) d).symm
  · intro i hi n
    obtain ⟨_,l,r,b,_⟩ := (all hi n).atEnd
    exact b.watchAt m l r
  · intro i j hi l e
    obtain ⟨_,a,_,b,_⟩ := get hi l e
    exact b.first (by omega) e
  · intro i j r hi l e hr v t
    obtain ⟨_,a,_,b,_⟩ := get hi l e
    exact b.high a l e hr v t
  · intro i j hi l e _
    obtain ⟨_,a,_,_,u⟩ := get hi l e
    exact u (by omega) e
  · intro i j hi l e _
    obtain ⟨_,a,_,b,u⟩ := get hi l e
    have g := b.line (by omega) e
    exact ⟨Nat.lt_of_lt_of_le b.pos g,u g (Nat.le_trans (P.le _ _) e)⟩
  intro i hi n
  obtain ⟨_,a,_,b,_⟩ := (all hi n).atEnd
  exact b.screen.later a

def limitF (n : Nat) (f : Nat → Nat) (i : Nat) := if i≤n then f i else i

theorem Housed.limit (v : Housed P f i) : Housed P (limitF P.n f) i := by
  obtain ⟨a,t,l,r,b,u⟩ := v
  refine ⟨a,t,l,r,b,?_⟩
  intro j h e
  rw [limitF,if_pos (Nat.le_trans e b.le),u h e]

theorem Tended.cover (m : P.Marked) (all : ∀ ⦃i⦄, 0<i → i≤P.n → Housed P f i) :
    Tended P (limitF P.n f) :=
  .build m (fun _ h => if_neg (Nat.not_le_of_lt h)) (fun _ i n => (all i n).limit)

end BM.Table
