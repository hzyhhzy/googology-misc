import BMTailPair
/-! Recover an old edge behind a projected column. A positive address
strictly before the anchor rules out a capped column. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


theorem Deck.clean (w : Deck P a v s)
    (hp : 0 < (P.project a v).p (P.project a v).n r)
    (he : (P.project a v).p (P.project a v).n r < a) : P.cutAt a v = 0 := by
  by_cases h : 0 < P.cutAt a v
  · by_cases e : P.cutAt a v < r
    · rw [w.zeroed h e] at hp;omega
    have s := w.valid.marked.row_le (Nat.le_refl _) (by omega : r ≤ P.cutAt a v)
    rw [w.atCut h] at s
    omega
  omega

theorem Deck.one_exact (w : Deck P a v s) :
    move a (v-a) ((P.project a v).p (P.project a v).n 1) = P.p P.n 1 :=
  w.exact (Nat.succ_pos _) (fun hp => (w.cut hp).1)

namespace Edit

theorem body_case (w : Edit P Q X Z C G d a s p q)
    (hy : G.root < (Z.quotient G d).n) : G.root+d*G.w < C.n := by
  have := w.width;have := w.n;omega

theorem source_edge (w : Edit P Q X Z C G d a s p q)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (hr : 0 < r) (need : y = (Z.quotient G d).n → r ≠ 1 →
      ∃ k, 0 < k ∧ 0 < Q.p y k ∧ Q.p y k < G.root) :
    Z.p (y+d*G.w) r = move G.root (d*G.w) (Q.p y r) := by
  have body := w.body_case (Nat.lt_of_lt_of_le hy hy')
  have deck := w.z.deck body
  have len := w.width
  have zn := w.via.size
  rw [←w.fresh.eq hy']
  rcases Nat.eq_or_lt_of_le hy' with eq|lt
  · subst y
    rw [len,←zn]
    by_cases e : r=1
    · subst r
      have t := deck.one_exact
      rw [Nat.add_sub_cancel_left] at t
      rw [w.z.body body,t]
    obtain ⟨k,_,hp,he⟩ := need rfl e
    rw [←w.fresh.eq (Nat.le_refl _),w.z.body body] at hp he
    have clean := deck.clean hp he
    have t := deck.exact hr (by omega)
    rw [Nat.add_sub_cancel_left] at t
    rw [w.z.body body,t]
  rw [w.z.past lt,deck.copy (by omega : G.root+d*G.w < y+d*G.w) (by omega),
    Nat.add_sub_cancel_left,Nat.add_sub_cancel]

theorem source_path (w : Edit P Q X Z C G d a s p q)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (hi : i ≤ G.root) (hi' : i = G.root → r < G.top) (hr : 0 < r)
    (need : y = (Z.quotient G d).n → ∃ k, 0 < k ∧ 0 < Q.p y k ∧ Q.p y k < G.root)
    (c : Chain Q r y i) : Chain Z r (y+d*G.w) i := by
  have v := w.z.image
  have low := Q.lt (by omega : 0 < y) r
  have ch := (c.next (by omega)).cut w.fresh (Nat.le_trans (Nat.le_of_lt low) hy')
  have hq : Q.p y r ≤ (Z.quotient G d).drop.n := by rw [drop_n];omega
  have e := (v.before.extend (Z.take_pre _)).path hq
    (ch.cut ((Z.quotient G d).take_pre _) hq)
  apply Chain.step
  rw [w.source_edge hy hy' hr (fun eq _ => need eq)]
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    exact e.trans (v.touch (hi' rfl))
  rw [move_lt lt] at e
  exact e

end Edit
end BM.Table
