import TowerShift
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-! Compare two subtrees through a third, whose stream lasts to the end of
the table. Equal outer prefixes force equality in the middle. -/
theorem between (C B A : Nat → Nat → Nat) (ht : 0 < t) (hs : 0 < s)
    (ord : ∀ u, 0<u → u ≤ t → ∀ j, 0<j →
      (∀ v, 0<v → v<u → ∀ z, 0<z → C v z=B v z ∧ B v z=A v z) →
      (∀ z, 0<z → z<j → C u z=B u z ∧ B u z=A u z) →
      C u j ≤ B u j ∧ B u j ≤ A u j)
    (all : ∀ v, 0<v → v<t → ∀ z, 0<z → C v z=A v z)
    (last : ∀ z, 0<z → z<s → C t z=A t z) : C t s ≤ A t s := by
  have upto : ∀ u, 0<u → u ≤ t → ∀ j, 0<j →
      C u j ≤ B u j ∧ B u j ≤ A u j ∨ u=t ∧ s<j := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u iu =>
      intro hu ut j
      induction j using Nat.strongRecOn with
      | ind j ij =>
        intro hj
        by_cases past : u=t ∧ s<j
        · exact .inr past
        apply Or.inl
        apply ord u hu ut j hj
        · intro v hv vu z hz
          have eq := all v hv (by omega) z hz
          have h := iu v vu hv (by omega) z hz
          omega
        intro z hz zj
        have h := ij z zj hz
        have eq : C u z=A u z := by
          rcases Nat.eq_or_lt_of_le ut with e|e
          · subst u;exact last z hz (by omega)
          exact all u hu e z hz
        omega
  have f := upto t ht (Nat.le_refl _) s hs
  omega

theorem compare_via (ab : a ≤ b) (bc : b ≤ c)
    (w : P.Rival a b) (z : P.Rival b c)
    (full : ∀ i, 0<i → b+i ≤ P.n → b ≤ P.p (b+i) 1) : P.Rival a c := by
  intro t ht le st mt s hs last
  apply between (fun i j => P.p (c+i) j)
    (fun i j => move b (c-b) (P.p (b+i) j))
    (fun i j => move a (c-a) (P.p (a+i) j)) ht hs _ mt last
  intro u hu ut j hj before prior
  constructor
  · apply z u hu (by omega) (fun i hi hi' => st i hi (by omega)) _ j hj
    · exact fun y hy hy' => (prior y hy hy').1
    exact fun v hv vu y hy => (before v hv vu y hy).1
  rw [←move_chain ab bc,move_le_iff]
  apply w u hu (by omega) (fun i hi hi' => full i hi (by omega)) _ j hj
  · intro y hy hy'
    have e := (prior y hy hy').2
    rw [←move_chain ab bc,move_eq_iff] at e
    exact e
  intro v hv vu y hy
  have e := (before v hv vu y hy).2
  rw [←move_chain ab bc,move_eq_iff] at e
  exact e

theorem rival_self (P : Table 2) (a : Nat) : P.Rival a a := by
  intro t _ _ _ _ s _ _
  exact move_low _ _ _

theorem tail_full (p : Tree P) (D : Table 2) (a : Nat)
    (i : Nat) (hi : 0<i) (le : D.n+1+i ≤ (glue D P a).n) :
    D.n+1 ≤ (glue D P a).p (D.n+1+i) 1 := by
  rw [glue_n] at le
  have u := p.low (by omega : 1<1+i) (by omega)
  rw [Nat.add_assoc,part D P a (by omega : 1<1+i) (by omega),move_ge u]
  omega

end BM.Table.Tower
