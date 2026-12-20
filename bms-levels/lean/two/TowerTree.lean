import BMConvert
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-! Low grafts at arbitrary one-based addresses, including an empty background.
The tail is a self-contained two-row tree. -/

def glue (D P : Table 2) (a : Nat) : Table 2 :=
  build 2 (D.n+P.n) fun i r =>
    if i ≤ D.n then D.p i r
    else if i = D.n+1 then (if r=1 then a else 0)
    else move 1 D.n (P.p (i-D.n) r)

@[simp] theorem glue_n (D P : Table 2) (a : Nat) : (glue D P a).n = D.n+P.n := rfl

theorem before (D P : Table 2) (a : Nat) : Pre D (glue D P a) := by
  refine ⟨by simp,?_⟩
  intro i hi r
  by_cases z : i=0
  · simp [z]
  by_cases e : r=0
  · simp [e]
  by_cases l : 2<r
  · rw [D.above l,(glue D P a).above l]
  unfold glue
  rw [build_p (by omega : i ≤ D.n+P.n) (by omega : 0<r) (by omega : r ≤ 2)]
  · rw [if_pos hi]
  rw [if_pos hi];exact D.lt (by omega) _

theorem start (ha : a ≤ D.n) (hn : 0 < P.n) (hr : 0 < r) :
    (glue D P a).p (D.n+1) r = if r=1 then a else 0 := by
  by_cases l : 2<r
  · rw [(glue D P a).above l,if_neg (by omega : r≠1)]
  unfold glue
  rw [build_p (by omega : D.n+1 ≤ D.n+P.n) hr (by omega : r ≤ 2)]
  · rw [if_neg (by omega : ¬ D.n+1 ≤ D.n),if_pos rfl]
  simp only [Nat.not_succ_le_self,if_false,if_true]
  split <;> omega

theorem part (D P : Table 2) (a : Nat) (hi : 1 < i) (hi' : i ≤ P.n) (r : Nat) :
    (glue D P a).p (D.n+i) r = move 1 D.n (P.p i r) := by
  by_cases e : r=0
  · rw [e,base,base,move_ge (by omega : 1 ≤ i-1)];omega
  by_cases l : 2<r
  · rw [(glue D P a).above l,P.above l,move_lt (by omega : 0<1)]
  have hx := P.lt (by omega : 0<i) r
  have hm := move_high 1 D.n (P.p i r)
  unfold glue
  rw [build_p (by omega : D.n+i ≤ D.n+P.n) (by omega : 0<r) (by omega : r ≤ 2)]
  · rw [if_neg (by omega : ¬ D.n+i ≤ D.n),if_neg (by omega : D.n+i ≠ D.n+1),
      Nat.add_sub_cancel_left]
  simp only [if_neg (by omega : ¬ D.n+i ≤ D.n),if_neg (by omega : D.n+i ≠ D.n+1),
    Nat.add_sub_cancel_left]
  omega

structure Tree (P : Table 2) : Prop where
  plain : P.Ordinary
  pos : 0 < P.n
  low : ∀ ⦃i⦄, 1 < i → i ≤ P.n → 0 < P.p i 1

theorem Tree.path (w : Tree P) (hi : 0 < i) (hi' : i ≤ P.n) : Chain P 1 i 1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i=1
    · subst i;exact .refl _
    have l := P.lt hi 1
    exact .step (ih _ l (w.low (by omega) hi') (by omega))

theorem Tree.last (w : Tree P) : Chain P 1 P.n 1 := w.path w.pos (Nat.le_refl _)

theorem shifted (D : Table 2) (a : Nat) (w : Chain P r i j)
    (hi : i ≤ P.n) (hj : 0 < j) : Chain (glue D P a) r (D.n+i) (D.n+j) := by
  have l := w.le
  have z := w.map (Q := glue D P a) (move 1 D.n) (by
    intro u hu hu'
    rw [move_ge (by omega : 1 ≤ u),Nat.add_comm u,← part D P a (by omega) (by omega)]
    exact .one _ _ _)
  rw [move_ge (by omega : 1 ≤ i),move_ge (by omega : 1 ≤ j),Nat.add_comm i,Nat.add_comm j] at z
  exact z

theorem plain (o : D.Ordinary) (p : Tree P) (ha : Chain D 1 D.n a) :
    (glue D P a).Ordinary := by
  intro x hx r
  have old := before D P a
  by_cases e : x ≤ D.n
  · rw [←old.eq e,←old.eq e]
    exact (o _ e r).pre old (Nat.le_trans (D.le _ _) e)
  by_cases e1 : x=D.n+1
  · rw [e1,start ha.le p.pos (by omega : 0 < r+1)]
    by_cases z : r=0
    · subst r
      rw [base,Nat.add_sub_cancel,if_pos rfl]
      exact ha.pre old (Nat.le_refl _)
    rw [if_neg (by omega : r+1 ≠ 1)];exact .zero _ _ _
  rw [glue_n] at hx
  let i := x-D.n
  have hi : 1<i := by unfold i;omega
  have hi' : i ≤ P.n := by unfold i;omega
  rw [show x=D.n+i by unfold i;omega,part D P a hi hi',part D P a hi hi']
  by_cases z : P.p i (r+1) = 0
  · rw [z,move_lt (by omega : 0<1)];exact .zero _ _ _
  have c := p.plain i hi' r
  have l := c.le
  rw [move_ge (by omega : 1 ≤ P.p i r),move_ge (by omega : 1 ≤ P.p i (r+1)),
    Nat.add_comm _ D.n, Nat.add_comm (P.p i (r+1)) D.n]
  exact shifted D a c (Nat.le_trans (P.le _ _) hi') (by omega)

theorem tree (q : Tree D) (p : Tree P) (ha : Chain D 1 D.n a) (pos : 0<a) :
    Tree (glue D P a) := by
  refine ⟨plain q.plain p ha,by rw [glue_n];have := q.pos;omega,?_⟩
  intro i hi hi'
  by_cases e : i ≤ D.n
  · rw [← (before D P a).eq e];exact q.low hi e
  by_cases z : i = D.n+1
  · rw [z,start ha.le p.pos Nat.one_pos,if_pos rfl];exact pos
  rw [glue_n] at hi'
  have y := p.low (by omega : 1 < i-D.n) (by omega)
  have v := part D P a (by omega : 1 < i-D.n) (by omega) 1
  rw [show D.n+(i-D.n)=i by omega] at v
  rw [v,move_ge (by omega : 1 ≤ P.p (i-D.n) 1)]
  omega

end BM.Table.Tower
