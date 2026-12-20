import TowerOrder
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

theorem sibling (p : Tree P) (ha : a ≤ D.n)
    (front : ∀ i, 0<i → i≤D.n → D.p i 1=a → 0<D.p i 2)
    (hi : i≤D.n) (hj : D.n<j) (z : Pair (glue D P a) 0 i j) :
    InOrder (glue D P a) 0 i j := by
  have le := z.le
  have e : D.p i 1=(glue D P a).p j 1 := ((before D P a).eq hi 1).trans z.eq
  have lt := D.lt z.pos 1
  have j1 : j=D.n+1 := by
    rw [glue_n] at le
    by_cases v : j=D.n+1
    · exact v
    have l := p.low (by omega : 1<j-D.n) (by omega)
    have w := part D P a (by omega : 1<j-D.n) (by omega) 1
    rw [Nat.add_sub_of_le (by omega : D.n ≤ j),move_ge l] at w
    omega
  subst j
  rw [start ha p.pos Nat.one_pos,if_pos rfl] at e
  have hs := front i z.pos hi e
  constructor
  · intro s s0 _
    by_cases f : s=1
    · subst s;exact Nat.le_of_eq z.eq.symm
    rw [start ha p.pos s0,if_neg f];omega
  intro tie
  have x := tie 2 (by decide)
  rw [start ha p.pos (by decide : 0<2),if_neg (by decide : 2≠1),
      ←(before D P a).eq hi] at x
  omega

theorem good_glue (d : D.Good) (p : Tree P) (g : P.Good) (cut : Chain D 1 D.n a)
    (short : ∀ ⦃r i j⦄, D.Pair r i j → a<j)
    (front : ∀ i, 0<i → i≤D.n → D.p i 1=a → 0<D.p i 2)
    (head : ∀ i, 1<i → i≤a → 0<D.p i 2)
    (first : Rival (glue D P a) 1 (D.n+1)) : (glue D P a).Good := by
  have ha := cut.le
  refine ⟨plain d.ordinary p cut,?_⟩
  intro r i j _ z
  by_cases old : j≤D.n
  · apply order_old d old (before _ _ _) z
    intro t st
    have h := short (restrict_pair z (before _ _ _) old)
    by_cases e : j+t≤D.n
    · exact e
    have lo := st (D.n+1-j) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : j ≤ D.n+1),start ha p.pos Nat.one_pos,
        if_pos rfl] at lo
    omega
  have ij := z.lt
  by_cases inside : i≤D.n
  · have row := z.row
    by_cases e : r=0
    · subst r;exact sibling p ha front inside (by omega) z
    rw [show r=1 by omega] at z ⊢
    exact cross_low p g ha head first inside (by omega) z
  obtain ⟨u,rfl⟩ : ∃ u,i=D.n+u := ⟨i-D.n,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v,j=D.n+v := ⟨j-D.n,by omega⟩
  exact order_inside g p ha (by omega) z

def Pure (P : Table 2) : Prop := ∀ i, 0<i → i≤P.n → P.p i 1=1 → 0<P.p i 2

theorem good_repeat (d : D.Good) (t : Tree D) (front : Pure D) (p : Tree P)
    (g : P.Good) (pr : Pre P (glue D P 1)) : (glue D P 1).Good := by
  refine good_glue d p g t.last ?_ front (by intro i hi hi';omega) ?_
  · intro r i j z;have := z.lt;have := z.pos;omega
  intro u hu le _ _ s _ _
  rw [glue_n] at le
  rw [Nat.add_assoc,part D P _ (by omega : 1<1+u) (by omega),
    show D.n+1-1=D.n by omega,←pr.eq (by omega : 1+u ≤ P.n)]
  exact Nat.le_refl _

theorem good_head (p : Tree P) (g : P.Good) (three : Three P) :
    (glue pair P 2).Good := by
  refine good_glue (diag_good 2 2) p g (.refl _) ?_ ?_ ?_ (head_rival p g three)
  · intro r i j z
    have eq := z.eq
    have l := z.lt
    have h := z.pos
    have le : j≤2 := z.le
    have row := z.row
    unfold pair at eq
    rw [diag_p (by omega : i≤2) (by omega : r+1≤2),diag_p le (by omega)] at eq
    omega
  · intro i hi hi' e
    have l := pair.lt hi 1
    rw [pair_n] at hi'
    omega
  intro i hi hi'
  rw [show i=2 by omega]
  decide

end BM.Table.Tower
