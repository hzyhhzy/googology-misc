import TowerHead
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

theorem restrict_pair (z : Pair X r i j) (v : Pre D X) (h : j ≤ D.n) :
    Pair D r i j := by
  have l := z.lt
  refine ⟨z.row,z.pos,l,h,z.path.cut v h,?_⟩
  rw [v.eq (by omega : i ≤ D.n),v.eq h,z.eq]

theorem order_old (g : D.Good) (l : j ≤ D.n) (pr : Pre D X) (z : Pair X r i j)
    (last : ∀ t, X.Stream j t → j+t ≤ D.n) : X.InOrder r i j := by
  have h := g.order (Nat.zero_le i) (restrict_pair z pr l)
  have ij := z.lt
  have hi : i≤D.n := by omega
  constructor
  · intro s hs e
    rw [←pr.eq l,←pr.eq hi]
    apply h.lead s hs
    intro u hu hu';rw [pr.eq l,pr.eq hi,e u hu hu']
  intro eq t ht _ st mt s hs es
  have jl := last t st
  have il : i+t≤D.n := by omega
  rw [←pr.eq jl,←pr.eq il]
  apply h.next _ t ht jl _ _ s hs
  · intro v hv hv';rw [pr.eq jl,pr.eq il,es v hv hv']
  · intro v hv;rw [pr.eq l,pr.eq hi,eq v hv]
  · intro u hu hu'
    rw [pr.eq (by omega : j+u ≤ D.n)]
    exact st u hu hu'
  intro u hu hu' v hv
  rw [pr.eq (by omega : j+u ≤ D.n),pr.eq (by omega : i+u ≤ D.n)]
  exact mt u hu hu' v hv

theorem later_path (p : Tree P) (a : Nat) (hj : D.n<j)
    (le : j ≤ (glue D P a).n) :
    Chain (glue D P a) 1 j (D.n+1) := by
  rw [glue_n] at le
  have c := shifted D a (p.path (by omega : 0<j-D.n) (by omega)) (by omega) Nat.one_pos
  rw [Nat.add_sub_of_le (by omega : D.n≤j)] at c
  exact c

theorem later_high (p : Tree P) (ha : a ≤ D.n) (hj : D.n<j)
    (le : j ≤ (glue D P a).n) :
    (glue D P a).p j 2 = 0 ∨ D.n < (glue D P a).p j 2 := by
  by_cases eq : j=D.n+1
  · left;rw [eq,start ha p.pos (by decide : 0<2),if_neg (by decide : 2≠1)]
  rw [glue_n] at le
  have h := part D P a (by omega : 1<j-D.n) (by omega) 2
  rw [Nat.add_sub_of_le (by omega : D.n ≤ j)] at h
  rw [h];unfold move;split <;> omega

theorem after_root (p : Tree P) (g : P.Good) (ha : a≤D.n)
    (hj : D.n<j) (le : j ≤ (glue D P a).n) (z : (glue D P a).p j 2 = 0) :
    (glue D P a).Rival (D.n+1) j := by
  by_cases eq : j=D.n+1
  · subst j;exact rival_self _ _
  have pair1 : Pair (glue D P a) 1 (D.n+1) j := by
    refine ⟨by decide,by omega,by omega,le,later_path p a hj le,?_⟩
    change (glue D P a).p (D.n+1) 2 = (glue D P a).p j 2
    rw [z,start ha p.pos (by decide : 0<2),if_neg (by decide : 2≠1)]
  have ord : InOrder (glue D P a) 1 (D.n+1) j := by
    obtain ⟨k,rfl⟩ : ∃ k, j=D.n+k := ⟨j-D.n,by omega⟩
    exact order_inside g p ha Nat.one_pos pair1
  apply ord.next
  intro s hs
  by_cases e : s=2
  · subst s;exact pair1.eq.symm
  rw [(glue D P a).above (by omega : 2<s),(glue D P a).above (by omega : 2<s)]

theorem cross_low (p : Tree P) (g : P.Good) (ha : a≤D.n)
    (head : ∀ i, 1<i → i≤a → 0<D.p i 2)
    (first : Rival (glue D P a) 1 (D.n+1))
    (hi : i≤D.n) (hj : D.n<j) (z : Pair (glue D P a) 1 i j) :
    InOrder (glue D P a) 1 i j := by
  have old := before D P a
  have ij := z.lt
  have le := z.le
  have pi := z.pos
  have path := (z.path.squeeze (later_path p a hj le) (by omega)).next
    (by omega : D.n+1≠i)
  rw [start ha p.pos Nat.one_pos,if_pos rfl] at path
  have q := z.eq
  change (glue D P a).p i 2=(glue D P a).p j 2 at q
  rw [←old.eq hi] at q
  have root : i=1 := by
    have hl := later_high p ha hj le
    have hd := D.lt pi 2
    by_cases b : 1<i
    · have := head i b path.le;omega
    omega
  subst i
  rw [lone] at q
  refine ⟨?_,fun _ => compare_via (by omega) (by omega) first
    (after_root p g ha hj le q.symm) (tail_full p D a)⟩
  intro s hs _
  by_cases e : s=2
  · rw [e,q.symm];omega
  rw [(glue D P a).above (by omega : 2<s)];omega

end BM.Table.Tower
