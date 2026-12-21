import ParenJointSupply
import ParenKin
/-!
Place a copy of T beyond H. Its first column inherits the
high rows of the original anchor. In each lower row its
parent is the current station b.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Cabin (T H M : Table h) (a b m : Nat) : Prop where
  ab : a≤b
  bh : b≤H.n
  pre : Pre H M
  mark : M.Marked
  slide : Slide T M a (H.n+1-a) m
  pivot : ∀ ⦃r⦄, 0<r → r<m → M.p (H.n+1) r=b

theorem Cabin.build (mt : P.Marked) (mh : Q.Marked) (ha : 0<a) (atp : a≤P.n)
    (bh : b≤Q.n) (hm : 1<m) (hh : m≤h)
    (old : ∀ ⦃i r⦄, i<a ∨ i=a ∧ r<m → Q.p i r=P.p i r)
    (c : Chain Q (m-1) b a) : ∃ M, Cabin P Q M a b m := by
  have ab := c.le
  let F := fun r => if r<m then b else P.p a r
  let U := Q.write F
  have pre : Pre Q U := Q.write_pre F
  have un : U.n=Q.n+1 := rfl
  have last : ∀ r, 0<r → U.p (Q.n+1) r=F r := by
    intro r hr
    by_cases l : h<r
    · rw [U.above l];unfold F;rw [if_neg (by omega : ¬r<m),P.above l]
    apply write_last hr (by omega)
    unfold F
    have := P.le a r
    split <;> omega
  have e : Slide (P.take a) U a (Q.n+1-a) m := by
    refine Slide.from_head atp ha (by omega) ?_ ?_ ?_
    · intro i r w;rw [←pre.eq (by omega : i≤Q.n),old w]
    · intro r hr;rw [Nat.add_sub_of_le (by omega : a≤Q.n+1),last r (by omega)]
      exact if_neg (by omega)
    intro r hr
    rw [Nat.add_sub_of_le (by omega : a≤Q.n+1)]
    by_cases z : r=0
    · subst r;exact .base _ (by omega)
    apply Chain.step
    rw [last r (by omega),show F r=b from if_pos hr]
    exact (mh.mono bh c (by omega)).pre pre bh
  have mu : U.Marked := by
    apply mh.extend pre un
    intro r hr _
    rw [un,last r hr,last (r+1) (by omega)]
    unfold F
    split
    · split
      · exact .refl _
      have eq : r+1=m := by omega
      have ca : Chain U r b a := (mh.mono bh c (by omega)).pre pre bh
      apply ca.trans
      have ap : Chain P r a (P.p a (r+1)) := .step (mt a atp r)
      exact ap.same fun i _ hi => by
        rw [←pre.eq (by omega : i≤Q.n),old (by omega : i<a ∨ i=a ∧ r<m)]
    rw [if_neg (by omega : ¬r+1<m)]
    exact (mt a atp r).same fun i _ hi => by
      have v := P.lt ha r
      rw [←pre.eq (by omega : i≤Q.n),old (.inl (by omega))]
  have v := e.append atp
  have eb := U.join_pre P a (move a (Q.n+1-a))
  refine ⟨_,ab,bh,pre.trans eb,v.headAt mt ?_,v,?_⟩
  · rw [show a+(Q.n+1-a)=U.n by omega,eb.take_eq];exact mu
  intro r hr rh
  rw [←eb.eq (by omega : Q.n+1≤U.n),last r hr];exact if_pos rh

theorem Cabin.detach (w : Cabin P Q X a b m) : Detached X b m Q.n := by
  have l := w.slide.len
  have ab := w.ab
  have bh := w.bh
  refine ⟨bh,w.pre.le,?_⟩
  intro x r hx lx hr he
  by_cases y : x=Q.n+1
  · subst x
    by_cases lo : r<m
    · rw [w.pivot hr lo];exact .inr ⟨rfl,.inr (by omega)⟩
    have eq := w.slide.high (by omega : m≤r)
    rw [Nat.add_sub_of_le (by omega : a≤Q.n+1)] at eq
    rw [eq]
    exact .inl (Nat.lt_of_lt_of_le (P.lt w.slide.pos r) ab)
  have eq := w.slide.copy (by omega : a<x-(Q.n+1-a)) (by omega) r
  rw [Nat.sub_add_cancel (by omega : Q.n+1-a≤x)] at eq
  rw [eq] at he ⊢
  by_cases le : P.p (x-(Q.n+1-a)) r<a
  · rw [move_lt le]
    exact .inl (by omega)
  rw [move_ge (by omega : a≤P.p (x-(Q.n+1-a)) r)] at he
  omega

end BM.Table
