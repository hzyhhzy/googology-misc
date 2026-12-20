import TowerRival
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

def Three (P : Table 2) : Prop := P.p 3 1=2 → P.p 3 2=0

theorem three_tail (w : Three D) (l : 2 ≤ D.n) (q : Tree Q) :
    Three (glue D Q 1) := by
  intro e
  by_cases le : 3 ≤ D.n
  · rw [←(before D Q 1).eq le] at e ⊢
    exact w e
  have z := start (D := D) (a := 1) (by omega) q.pos Nat.one_pos
  rw [show D.n+1=3 by omega,if_pos rfl] at z
  omega

theorem three_pair (p : Tree P) : Three (glue pair P 2) := by
  intro _
  exact start (D := pair) (a := 2) (by decide) p.pos (by decide : 0<2)

theorem col_two (P : Table 2) (_hs : 0<s) (le : s≤2) :
    (glue pair P 2).p 2 s = 1 := by
  rw [←(before pair P 2).eq (by decide : 2≤pair.n)]
  unfold pair
  rw [diag_p (by decide) le]

theorem col_three (p : Tree P) (hs : 0<s) :
    (glue pair P 2).p 3 s = if s=1 then 2 else 0 := start (by decide) p.pos hs

theorem head_part (ht : 0<t) (le : 1+t≤P.n) (r : Nat) :
    (glue pair P 2).p (3+t) r = move 1 2 (P.p (1+t) r) := by
  rw [show 3+t=pair.n+(1+t) by rw [pair_n];omega]
  exact part pair P 2 (by omega) le r

theorem head_rival (p : Tree P) (g : P.Good) (f : Three P) : (glue pair P 2).Rival 1 3 := by
  intro t ht le _ mt s hs e
  rw [glue_n,pair_n] at le
  rw [head_part ht (by omega),show 3-1=2 by rfl,move_le_iff]
  by_cases h : 1=t
  · subst t
    by_cases top : 2<s
    · rw [P.above top];omega
    rw [col_two P hs (by omega)]
    have := P.lt (by omega : 0<1+1) s
    omega
  by_cases h2 : t=2
  · subst t
    rw [col_three p hs]
    by_cases first : s=1
    · rw [if_pos first];have := P.lt (by omega : 0<1+2) s;omega
    have e1 := e 1 Nat.one_pos (by omega)
    rw [head_part (by omega : 0<2) (by omega),col_three p Nat.one_pos,if_pos rfl,
      show 3-1=2 by rfl,move_eq_iff] at e1
    have z := f e1
    by_cases second : s=2
    · subst s;exact Nat.le_of_eq z
    rw [P.above (by omega : 2<s)];omega
  have nt : 2<t := by omega
  have g2 := mt 2 (by omega) nt 2 (by omega)
  rw [head_part (by omega : 0<2) (by omega),col_three p (by omega : 0<2),
    show 3-1=2 by rfl,move_eq_iff,if_neg (by omega : 2≠1)] at g2
  have o : Pair P 1 1 3 :=
    ⟨by decide,by decide,by decide,by omega,p.path (by decide) (by omega),
      (lone P 2).trans g2.symm⟩
  have v : Rival P 1 3 := (g.order (Nat.zero_le _) o).next (by
    intro j hj
    by_cases eq : j=2
    · subst j;exact o.eq.symm
    rw [P.above (by omega : 2<j),lone])
  obtain ⟨z,rfl⟩ : ∃ z, t=2+z := ⟨t-2,by omega⟩
  have equal : ∀ u, 0<u → u≤z → ∀ j, 0<j → (u=z → j<s) →
      P.p (3+u) j = move 1 2 (P.p (1+u) j) := by
    intro u hu uz j hj last
    have fact : (glue pair P 2).p (3+(2+u)) j =
        move 1 2 ((glue pair P 2).p (1+(2+u)) j) := by
      rcases Nat.eq_or_lt_of_le uz with l|l
      · subst u;exact e j hj (last rfl)
      exact mt _ (by omega) (by omega) j hj
    rw [head_part (by omega : 0<2+u) (by omega),show 1+(2+u)=3+u by omega,
      head_part hu (by omega),move_eq_iff] at fact
    exact fact
  rw [show 1+(2+z)=3+z by omega,head_part (by omega : 0<z) (by omega)]
  have high : ∀ u, 0<u → u≤z → 3≤move 1 2 (P.p (1+u) 1) := by
    intro u hu uz
    have po := p.low (by omega : 1<1+u) (by omega)
    rw [move_ge po];omega
  by_cases esc : P.p (3+z) 1<3
  · have hlast := high z (by omega) (by omega)
    by_cases r : s=1
    · subst s;omega
    have := equal z (by omega) (by omega) 1 Nat.one_pos (by omega)
    omega
  apply v z (by omega) (by omega) _ _ s hs
  · exact fun j hj lo => equal z (by omega) (Nat.le_refl _) j hj (fun _ => lo)
  · intro u hu uz
    rcases Nat.eq_or_lt_of_le uz with l|l
    · subst u;omega
    rw [equal u hu uz 1 Nat.one_pos (by intro;omega)]
    exact high u hu uz
  exact fun u hu uz j hj => equal u hu (Nat.le_of_lt uz) j hj (by intro;omega)

end BM.Table.Tower
