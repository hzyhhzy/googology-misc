import ParenMapped
/-!
A finite sequence of sibling copies followed by a strictly
larger sibling. Remove all copies in any rebased background.
This will also compare two different numbers of copies.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {f g : Nat → Nat}

structure Series (X A Y : Table h) (t m k : Nat) : Prop where
  strip : Strip X A t m k
  cut : Slot X Y t h (t+k*m) t

def Supplied (P A : Table h) (t a m k : Nat) (g : Nat → Nat) : Prop :=
  ∀ j, j < k → ∃ f, Rebase A (P.take (a+(j+1)*m)) t (a+j*m) f ∧ ∀ i, i ≤ t → f i=g i

theorem Rebase.advance (e : Rebase X P t a f) (hi : t+i ≤ X.n) :
    Rebase X P (t+i) (a+i) f := by
  refine ⟨e.toEmb,hi,?_,by have := e.length;omega,?_,fun h l => e.exact (by omega) l⟩
  · by_cases pos : 0 < i
    · rw [e.index pos hi];exact Nat.le_refl _
    rw [show i=0 by omega];exact e.front
  intro j hj hu
  rw [e.place (by omega) hu];omega

theorem Series.supplied (w : Series X A Y t m k) (l : Rebase X P t a f)
    (e : ∀ i, i ≤ t → f i=g i) : Supplied P A t a m k g := by
  intro j hj
  have le : t+(j+1)*m ≤ X.n := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
    w.cut.le
  have u := (w.strip.copy hj).back.comp ((l.cut le).advance
    (by rw [take_n,Nat.min_eq_left le,Nat.succ_mul];omega : t+j*m ≤ (X.take (t+(j+1)*m)).n))
  refine ⟨_,u,?_⟩
  intro i hi;rw [Function.comp_apply,move_lt (by omega : i < t+1),e _ hi]

theorem Supplied.absorb [R : Rank h] (d : Supplied P A t a m k g)
    (w : Sibling A Y t) (slot : Slot P Q a h (a+k*m) a) (mp : P.Marked)
    (mq : Q.Marked) (r : Rebase Y Q t a g) : P ≈ʳ Q := by
  induction k generalizing P with
  | zero =>
    rw [slot.exact_prefix (by simp)]
    exact .refl _
  | succ k ih =>
    have he : a+k*m ≤ a+(k+1)*m := by rw [Nat.succ_mul];omega
    obtain ⟨U,uq,pu,same⟩ := slot.cut_insert (by omega : a ≤ a+k*m) he
    have mu : U.Marked := uq.marked mq (by rw [←same];exact mp.take _)
    have rest : Supplied U A t a m k g := by
      intro j hj
      rw [←same_pre same (Nat.add_le_add_left (Nat.mul_le_mul_right m hj) a)]
      exact d _ (by omega)
    obtain ⟨f,l,eq⟩ := d k (Nat.lt_succ_self k)
    have right := r.comp uq.back
    have rhs : Rebase Y (U.take U.n) t (a+k*m) (move (a+1) (a+k*m-a) ∘ g) := by
      rw [take_all U (Nat.le_refl _)];exact right
    refine (w.rebased pu mp mu l rhs (Nat.le_refl _) ?_).trans (ih rest uq mu)
    intro i hi
    rw [Function.comp_apply,move_lt (by have := r.old hi;omega : g i < a+1),eq _ hi]

theorem Series.absorb [R : Rank h] (w : Series X A Y t m k)
    (s : Sibling A Y t) (mp : P.Marked) (mq : Q.Marked)
    (l : Rebase X P t a f) (r : Rebase Y Q t a g) (bg : P.take a=Q.take a)
    (e : ∀ i, i ≤ t → f i=g i) : P ≈ʳ Q :=
  (w.supplied l e).absorb s (w.cut.mapTail l r bg e) mp mq r

theorem Series.compare [R : Rank h] (w : Series X A Y t m k)
    (v : Series Z A Y t m l) (s : Sibling A Y t)
    (mp : P.Marked) (mq : Q.Marked) (p : Rebase X P t a f) (q : Rebase Z Q t a g)
    (bg : P.take a=Q.take a) (e : ∀ i, i ≤ t → f i=g i) : P ≈ʳ Q := by
  obtain ⟨U,H,u,b,c⟩ := p.fresh w.cut.common w.cut.ge
  have mu := u.marked s.mark (by rw [←b];exact mp.take _)
  exact (w.absorb s mp mu p u b c).trans
    (v.absorb s mq mu q u (bg.symm.trans b)
      (fun i hi => (e i hi).symm.trans (c i hi))).symm

end BM.Table
