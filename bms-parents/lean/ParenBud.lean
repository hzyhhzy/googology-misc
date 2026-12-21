import ParenGraftFair
/-!
Append a single column with the same parent through row m.
The small comparison candidate and the repeat command use this form.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def bud (P : Table h) (a m : Nat) :=
  build h (P.n+1) fun i r => if i≤P.n then P.p i r else if r≤m then a else 0

@[simp] theorem bud_n (P : Table h) (a m : Nat) : (P.bud a m).n=P.n+1 := rfl

theorem bud_pre (P : Table h) (a m : Nat) : Pre P (P.bud a m) := by
  refine ⟨by rw [bud_n];omega,?_⟩
  intro i hi r
  by_cases z : i=0
  · simp [z]
  by_cases b : r=0
  · simp [b]
  by_cases l : r≤h
  · rw [bud,build_p (by omega : i≤P.n+1) (by omega) l
      (by rw [if_pos hi];exact P.lt (by omega) _),if_pos hi]
  rw [P.above (by omega : h<r),(P.bud a m).above (by omega : h<r)]

theorem bud_at (ha : a≤P.n) (hm : m≤h) (hr : 0<r) :
    (P.bud a m).p (P.n+1) r=if r≤m then a else 0 := by
  by_cases l : r≤h
  · rw [bud,build_p (Nat.le_refl _) hr l
      (by rw [if_neg (by omega : ¬P.n+1≤P.n)];split <;> omega),if_neg (by omega : ¬P.n+1≤P.n)]
  rw [above _ (by omega : h<r),if_neg (by omega)]

structure Bud (P : Table h) (a m : Nat) : Prop where
  ord : P.Ordinary
  pos : 0<a
  row : 0<m
  hh : m≤h
  last : Chain P 1 P.n a

namespace Bud

theorem hit (z : Bud P a m) (hr : 0<r) (lo : r≤m) :
    (P.bud a m).p (P.n+1) r=a := by rw [bud_at z.last.le z.hh hr,if_pos lo]

theorem clear (z : Bud P a m) (hi : m<r) :
    (P.bud a m).p (P.n+1) r=0 := by rw [bud_at z.last.le z.hh (by omega : 0<r),if_neg (by omega)]

theorem top (z : Bud P a m) : (P.bud a m).top=m := by
  apply control_unique
  · right;rw [bud_n,z.hit z.row (Nat.le_refl _)];exact Nat.ne_of_gt z.pos
  intro s hs;rw [bud_n,z.clear hs]

theorem live (z : Bud P a m) : (P.bud a m).Live := by
  unfold Live;rw [z.top];exact z.row

theorem root (z : Bud P a m) : (P.bud a m).root=a := by
  rw [z.live.root_eq,bud_n,z.top,z.hit z.row (Nat.le_refl _)]

theorem ordinary (z : Bud P a m) : (P.bud a m).Ordinary := by
  intro i hi r
  rw [bud_n] at hi
  by_cases l : i≤P.n
  · rw [←(P.bud_pre a m).eq l,←(P.bud_pre a m).eq l]
    exact (z.ord i l r).pre (P.bud_pre _ _) (Nat.le_trans (P.le _ _) l)
  have e : i=P.n+1 := by omega
  subst i
  by_cases u : r+1≤m
  · rw [z.hit (by omega) u]
    rcases r with _|r
    · rw [base,Nat.add_sub_cancel]
      exact z.last.pre (P.bud_pre _ _) (Nat.le_refl _)
    rw [z.hit (by omega) (by omega)];exact .refl _
  rw [z.clear (by omega : m<r+1)];exact .zero _ _ _

theorem ordered (z : Bud P a m) (p : (P.bud a m).Pair r x (P.n+1)) (xa : x≤a) :
    (P.bud a m).InOrder r x (P.n+1) := by
  have le : m<r+1 := by
    apply Nat.lt_of_not_ge;intro h
    have e := p.eq
    rw [z.hit (by omega) (by omega)] at e
    have := (P.bud a m).lt p.pos (r+1)
    omega
  constructor
  · intro y hy _;rw [z.clear (by omega : m<y)];omega
  intro _ v hv vb;rw [bud_n] at vb;omega

theorem fair (z : Bud P a m) (g : P.Good) : Fair (P.bud a m) (P.n+1) a m := by
  have h := z.last.le
  refine ⟨⟨z.ordinary,z.pos,by omega,Nat.le_refl _,by rw [bud_n];omega,?_,?_⟩,?_,?_⟩
  · intro y hy hu;rw [bud_n] at hu
    rw [show y=P.n+1 by omega,z.hit (by omega) z.row];omega
  · intro y r hy hu hr _;rw [bud_n] at hu
    rw [show y=P.n+1 by omega,bud_at h z.hh hr]
    split
    · exact Safe.of_le (Nat.le_refl _) (by omega)
    exact .zero _ _ _
  · rw [Nat.add_sub_cancel,(P.bud_pre a m).take_eq];exact g
  intro r x y hy ok p
  have e := p.le
  rw [bud_n] at e
  have f : y=P.n+1 := by omega
  subst y
  exact z.ordered p (by have := p.lt;unfold Inspect at ok;omega)

end Bud
end BM.Table
