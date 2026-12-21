import ParenGrant
/-!
A row-one controller repeats independent blocks. A descent
using l copies can therefore be supplied before any k remaining
copies. This also works in larger backgrounds.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {Z U V : Table h} {f g : Nat → Nat}

theorem Live.free_power (hl : Q.Live) (ht : Q.top = 1) (hq : Q.n = a+1) (l k : Nat) :
    Slot (Q.expand (l+k)) (Q.expand k) a h (Q.expand l).n a := by
  have hh := hl.root_w
  have lt := hl.lt
  rw [hl.expand_n l,show Q.n-1=a by omega]
  apply Slot.from_off (by rw [hl.expand_n];omega) (by rw [hl.expand_n,hl.expand_n,Nat.add_mul];omega)
  · intro i hi r
    rw [expand_old (by omega : i < Q.n),expand_old (by omega : i < Q.n)]
  intro x hx hx' r hr
  obtain ⟨j,y,hj,hy,hy',rfl⟩ := hl.block (by omega : Q.root ≤ x) hx'
  have pos : 0 < j := by
    by_cases h : j = 0
    · rw [h,Nat.zero_mul,Nat.add_zero] at hx;omega
    omega
  have hw := Nat.mul_le_mul_right Q.w (show 1 ≤ j from pos)
  rw [Nat.one_mul] at hw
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

variable [R : Rank h]

theorem Slot.cover_desc (w : Slot P Z a h p a) (v : Slot Q Z a h q a)
    (mp : P.Marked) (mq : Q.Marked) (mz : Z.Marked)
    (b : Rebase X (P.take p) t a f) (up : Emb Y (Q.take q) g)
    (same : ∀ i, i ≤ t → f i = g i)
    (sep : t < Y.n → a < g (t+1)) (ty : t ≤ Y.n)
    (old : X.take t = Y.take t) (my : Y.Marked) (desc : Desc Y X) :
    P ≼ʳ Q := by
  have hfront : Emb (Y.take t) (Z.take a) f := by
    have k := b.background
    rw [take_take,Nat.min_eq_right w.left,w.common,old] at k
    exact k
  have hsize : (Z.take a).n = a := Nat.min_eq_left w.ge
  have c := hfront.join ty
  rw [hsize] at c
  let U := (Z.take a).join Y t f
  have front : Pre (Z.take a) U := join_pre _ _ _ _
  have ubg : U.take a = Z.take a := by
    have e := front.take_eq
    rw [hsize] at e
    exact e
  have mu : U.Marked := c.marked my (by rw [ubg];exact mz.take _)
  have restore := c.restore (Q := Q.take q)
    (by rw [ubg,←v.common];exact take_pre_of_le _ v.left) up
    (fun i hi => (retarget_old hi _ _).trans (same _ hi)) sep
  have iv := insert_slot front w.ge
  have mv := insert_marked front w.ge mu mz
  have hp := (U.insert_pre Z a).take_eq
  have low : U.insert Z a ≼ʳ Q := by
    apply Emb.rank (f := retarget U.n q (combo t a id g)) _ mq
    apply (iv.trans v.flip).emb
    · rw [hp];exact restore
    exact fun _ hi => combo_old hi
  refine Weak.trans ((w.trans iv.flip).transport mp mv b
    (g := retarget t a f) ?_ old (fun i hi => (retarget_old hi _ _).symm) my desc) low
  rw [hp]
  exact c


end BM.Table
