import ParenCross
/-!
Compare arbitrarily many independent copies by comparing a
single block with a group of blocks. All columns strictly before
the cut keep their addresses.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {U V : Table h} {f g : Nat → Nat}

theorem Live.independent (hl : Q.Live) (ht : Q.top = 1) (hq : Q.root = a+1) (l k : Nat) :
    Slot (Q.expand (l+k)) (Q.expand k) a h (a+l*Q.w) a := by
  have hh := hl.root_w
  have lt := hl.lt
  apply Slot.from_off (by rw [hl.expand_n];omega) (by rw [hl.expand_n,hl.expand_n,Nat.add_mul];omega)
  · intro i hi r
    rw [expand_old (by omega : i < Q.n),expand_old (by omega : i < Q.n)]
  intro x hx hx' r hr
  obtain ⟨j,y,hj,hy,hy',rfl⟩ := hl.block (by omega : Q.root ≤ x) hx'
  rw [show y+j*Q.w+l*Q.w=y+(j+l)*Q.w by rw [Nat.add_mul];omega]
  rcases Nat.eq_or_lt_of_le hy with h|h
  · subst y
    rw [hl.expand_head (by omega : j+l ≤ l+k) (by omega),
      hl.expand_head hj (by omega),move_lt (by have := Q.lt hl.pos r;omega : Q.p Q.root r < a+1)]
  rw [hl.expand_copy h hy' (by omega : j+l ≤ l+k),hl.expand_copy h hy' hj,Nat.add_mul]
  rcases Nat.lt_or_ge (Q.p y r) Q.root with u|u
  · rw [move_lt u,move_lt u,move_lt (by omega : Q.p y r < a+1)]
  rw [move_ge u,move_ge u,move_ge (by omega : a+1 ≤ Q.p y r+j*Q.w)]
  omega


def FixedCover (P Q : Table h) (a : Nat) :=
  ∃ f, Emb P Q f ∧ ∀ i, i ≤ a → f i = i

theorem FixedCover.stack (w : Slot P X a h p a) (v : Slot Q Y a h q a)
    (early : FixedCover (P.take p) (Q.take q) a)
    (later : FixedCover X Y a) : FixedCover P Q a := by
  obtain ⟨f,e,ef⟩ := early
  obtain ⟨g,b,bg⟩ := later
  have zh := v.back
  have d : ∀ i, i ≤ a → f (move (a+1) (p-a) i) = move (a+1) (q-a) (g i) := by
    intro i hi
    rw [bg i hi,move_lt (by omega : i < a+1),move_lt (by omega : i < a+1),ef i hi]
  have sep : a < X.n → f p < move (a+1) (q-a) (g (a+1)) := by
    intro h
    have ey := b.mono (Nat.lt_succ_self a) h
    have q' := e.bound
    rw [take_n,take_n,Nat.min_eq_left w.le,Nat.min_eq_left v.le] at q'
    rw [bg a (Nat.le_refl _)] at ey
    rw [move_ge ey]
    omega
  refine ⟨_,w.back.combine (e.extend (Q.take_pre _)) (b.comp zh.toEmb) d sep,?_⟩
  intro i hi
  rw [combo_old (Nat.le_trans hi w.left),ef i hi]

theorem FixedCover.copies (z : FixedCover P.drop (Q.expand l) a)
    (hp : P.Live) (hq : Q.Live) (tp : P.top = 1) (tq : Q.top = 1)
    (cp : P.root = a+1) (cq : Q.root = a+1) (k : Nat) :
    ∃ j, FixedCover (P.expand k) (Q.expand j) a := by
  induction k with
  | zero => rw [expand_zero];exact ⟨l,z⟩
  | succ k ih =>
    obtain ⟨j,rep⟩ := ih
    rw [Nat.add_comm k 1]
    refine ⟨l+1+j,FixedCover.stack (hp.independent tp cp 1 k)
      (hq.independent tq cq (l+1) j) ?_ rep⟩
    have hp' : P.drop.n = a+1*P.w := by rw [drop_n,Nat.one_mul];have := hp.root_w;omega
    have hq' : (Q.expand l).n = a+(l+1)*Q.w := by
      rw [hq.expand_n,Nat.succ_mul];have := hq.root_w;omega
    have u := P.expand_pre (by omega : 0 ≤ 1+k)
    rw [expand_zero] at u
    have b := u.take_eq
    have c := (Q.expand_pre (by omega : l ≤ l+1+j)).take_eq
    rw [hp'] at b;rw [hq'] at c
    rw [b,c];exact z

end BM.Table
