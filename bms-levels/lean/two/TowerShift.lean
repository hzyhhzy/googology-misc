import TowerGlue
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-! Local standardness is preserved inside a grafted suffix. -/

theorem undo (D : Table 2) (a : Nat) (hi : 1<i) (hi' : i≤P.n) (r : Nat) :
    (glue D P a).p (D.n+i) r - D.n = P.p i r := by
  rw [part D P a hi hi'];unfold move;split <;> omega

theorem path_back (h : Chain (glue D P a) r (D.n+j) (D.n+i))
    (hi : 0<i) (hj : j ≤ P.n) : Chain P r j i := by
  have m := h.map (Q := P) (fun z => z-D.n) (by
    intro y hy hy'
    have hz : 1 < y-D.n := by omega
    have q := undo (P := P) D a hz (by omega) r
    rw [show D.n+(y-D.n)=y by omega] at q
    rw [q];exact .one _ _ _)
  simpa using m

theorem upper (ha : a ≤ D.n) (hi : 0<i) (hi' : i ≤ P.n) (e : i=1 → 1<r) :
    (glue D P a).p (D.n+i) r = move 1 D.n (P.p i r) := by
  by_cases f : i=1
  · have hr := e f
    subst i
    rw [start ha hi' (by omega : 0<r),if_neg (by omega : r≠1),lone,move_zero]
  exact part _ _ _ (by omega) hi' _

theorem match_part (D P : Table 2) (a : Nat) (hi : 0<i) (hij : i ≤ j)
    (ht : 0<t) (le : j+t ≤ P.n) (r : Nat) :
    move (D.n+i) (D.n+j-(D.n+i)) ((glue D P a).p (D.n+i+t) r) =
    move 1 D.n (move i (j-i) (P.p (i+t) r)) := by
  rw [Nat.add_assoc D.n i,part D P a (by omega : 1<i+t) (by omega),
    Nat.add_comm D.n i,Nat.add_comm D.n j,move_both hi hij]

theorem rival_inside (p : Tree P) (hi : 0<i) (hij : i < j) (v : P.Rival i j)
    (D : Table 2) (a : Nat) : Rival (glue D P a) (D.n+i) (D.n+j) := by
  intro t ht nt st mt s hs e
  rw [glue_n] at nt
  have l : j+t ≤ P.n := by omega
  have m := match_part D P a hi (Nat.le_of_lt hij) ht l
  rw [m,Nat.add_assoc D.n j,part D P a (by omega : 1<j+t) l,move_le_iff]
  apply v t ht l _ _ s hs
  · intro r hr hr'
    have f := e r hr hr'
    rw [m,Nat.add_assoc D.n j,part D P a (by omega : 1<j+t) l,move_eq_iff] at f
    exact f
  · intro y hy hy'
    have z := st y hy hy'
    have lo := p.low (by omega : 1<j+y) (by omega)
    rw [Nat.add_assoc D.n j,part D P a (by omega : 1<j+y) (by omega),move_ge lo] at z
    omega
  intro y hy hy' r hr
  have f := mt y hy hy' r hr
  rw [match_part D P a hi (Nat.le_of_lt hij) hy (by omega),Nat.add_assoc D.n j,
    part D P a (by omega : 1<j+y) (by omega),move_eq_iff] at f
  exact f

theorem order_inside (g : P.Good) (p : Tree P) (ha : a ≤ D.n)
    (hi : 0<i) (z : Pair (glue D P a) r (D.n+i) (D.n+j)) :
    InOrder (glue D P a) r (D.n+i) (D.n+j) := by
  have ij : i<j := by have := z.lt;omega
  have le : j≤P.n := by have m := z.le;rw [glue_n] at m;omega
  have l : i≤P.n := by omega
  have e := z.eq
  have lj : 1 < j := by omega
  rw [part D P a lj le] at e
  have top : i=1 → 0<r := by
    intro one
    apply Classical.byContradiction
    intro neg
    rw [one,show r=0 by omega,start ha (by omega : 0<P.n) Nat.one_pos,
        if_pos rfl,move_ge (p.low lj le)] at e
    have := p.low lj le;omega
  have eq := fun s (hs : r<s) => upper (P := P) ha hi l (r := s) (by
    intro f;have := top f;omega)
  rw [eq (r+1) (by omega),move_eq_iff] at e
  have w : P.Pair r i j := ⟨z.row,hi,ij,le,path_back z.path hi le,e⟩
  have o := g.order (Nat.zero_le i) w
  constructor
  · intro s hs es
    rw [part D P a lj le,eq s hs,move_le_iff]
    apply o.lead s hs
    intro u hu hu'
    have v := es u hu hu'
    rw [part D P a lj le,eq u hu,move_eq_iff] at v
    exact v
  intro tie
  apply rival_inside p hi ij _ D a
  apply o.next
  intro s hs
  have v := tie s hs
  rw [part D P a lj le,eq s hs,move_eq_iff] at v
  exact v

end BM.Table.Tower
