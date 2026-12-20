import TowerCombine
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-! A base block has one root and any positive number of identical high leaves. -/
def star (b : Nat) : Table 2 := build 2 b fun _ _ => 1

@[simp] theorem star_n (b : Nat) : (star b).n=b := rfl

theorem star_at (hi : 1<i) (le : i≤b) (hr : 0<r) (hr' : r≤2) :
    (star b).p i r=1 := build_p (f := fun _ _ => 1) le hr hr' hi

theorem star_path (hi : 0<i) (le : i≤b) : Chain (star b) 1 i 1 := by
  by_cases eq : i=1
  · subst i;exact .refl _
  apply Chain.step
  rw [star_at (b := b) (by omega : 1<i) le Nat.one_pos (by decide)]
  exact .refl _

theorem star_tree (l : 2≤b) : Tree (star b) := by
  refine ⟨?_,by rw [star_n];omega,?_⟩
  · intro i hi r
    rw [star_n] at hi
    by_cases u : 1<i
    · by_cases v : 2 < r+1
      · rw [(star b).above v];exact .zero _ _ _
      rw [star_at u hi (by omega : 0<r+1) (by omega)]
      by_cases e : r=0
      · subst r;rw [base]
        exact star_path (by omega) (by omega)
      rw [star_at u hi (by omega : 0<r) (by omega)]
      exact .refl _
    have z := (star b).le i (r+1)
    have h := (star b).lt_of_ne (i := i) (r := r+1)
    rw [show (star b).p i (r+1)=0 by
      by_cases e : (star b).p i (r+1)=0
      · exact e
      have := h e;omega]
    exact .zero _ _ _
  intro i hi hi'
  rw [star_at (b := b) hi hi' Nat.one_pos (by decide)]
  decide

theorem star_good (l : 2≤b) : (star b).Good := by
  refine ⟨(star_tree l).plain,?_⟩
  intro r i j _ z
  have e := z.eq
  have hi := z.pos
  have ij := z.lt
  have le : j ≤ b := z.le
  have row := z.row
  rw [star_at (by omega : 1<j) le (by omega : 0<r+1) (by omega)] at e
  have pi := (star b).lt hi (r+1)
  have ni : 1<i := by omega
  constructor
  · intro s hs _
    by_cases g : s≤2
    · rw [star_at ni (by omega : i≤b) (by omega : 0<s) g,
        star_at (by omega : 1<j) le (by omega : 0<s) g]
      omega
    rw [(star b).above (by omega : 2<s)];omega
  intro _ t ht nt st
  have h := st 1 Nat.one_pos ht
  rw [star_n] at nt
  rw [star_at (by omega : 1<j+1) (by omega : j+1≤b) (by decide) (by decide)] at h
  omega

structure Crown (P : Table 2) : Prop where
  tree : Tree P
  wide : 2 ≤ P.n
  good : P.Good
  front : Pure P
  third : Three P

theorem base_crown (l : 2≤b) : Crown (star b) := by
  refine ⟨star_tree l,l,star_good l,?_,?_⟩
  · intro i hi le e
    have := (star b).lt hi 1
    rw [star_at (b := b) (by omega : 1<i) le (by decide : 0<2) (by decide)]
    decide
  intro eq
  have z := (star b).bound Nat.one_pos (show (star b).p 3 1≠0 by omega)
  rw [star_at (b := b) (by decide : 1<3) z.1 Nat.one_pos (by decide)] at eq
  omega

theorem next_crown (p : Tree P) (g : P.Good) (three : Three P) :
    Crown (glue pair P 2) := by
  refine ⟨tree pair_tree p (.refl _) (by decide),by simp,good_head p g three,
    ?_,three_pair p⟩
  intro i hi le low
  by_cases u : i≤2
  · have := (glue pair P 2).lt hi 1
    rw [show i=2 by omega,col_two _ (by decide) (by decide)]
    decide
  by_cases eq : i=3
  · rw [eq,col_three p Nat.one_pos,if_pos rfl] at low
    omega
  rw [glue_n,pair_n] at le
  have x := part pair P 2 (by omega : 1<i-2) (by omega) 1
  have h := p.low (by omega : 1<i-2) (by omega)
  rw [pair_n,show 2+(i-2)=i by omega,move_ge h] at x
  omega

end BM.Table.Tower
