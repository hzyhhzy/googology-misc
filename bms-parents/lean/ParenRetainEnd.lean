import ParenLoaded
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- When the last column reaches a on row one, every later
seam does too. The extra turn supplies that last seam. -/
theorem Live.rowOneReturn (w : X.Live) (mx : X.Marked) (high : 1<X.top)
    (c : Chain X 1 X.n a) (n : Nat) :
    Chain (X.expand (n+1)) 1 ((X.expand n).n+1) a := by
  have eq : (X.expand n).n+1=X.n+n*X.w := by
    rw [w.expand_n];have := w.npos;omega
  have b := w.turn.expand_ret (mx.turn w) (by rw [w.turn_top];exact high : 1<X.turn.top)
    (Nat.le_refl n)
  rw [w.turn_root,w.turn_w,w.after_turn] at b
  rw [eq]
  apply b.trans
  apply c.same
  intro x _ hx
  rcases Nat.eq_or_lt_of_le hx with e|l
  · subst x;rw [w.expand_seam (Nat.succ_pos _),seam,if_pos high]
  exact expand_old l _ _

variable [R : Rank h]

/-- Move an embedded suffix after an entire expansion term,
keeping its old parent addresses in the retained background. -/
theorem Live.keepSuffix (w : X.Live) (mx : X.Marked) (high : 1<X.top)
    (e : Emb P X.drop f) (a0 : a<P.n) (c : Chain X 1 X.n (f (a+1))) (n : Nat) :
    let B := X.expand n
    B.join P a f ≺ʳ X := by
  have z := w.rowOneReturn mx high c n
  have pos := e.pos (by omega : 0<a+1) a0
  have l := e.size (by omega : a+1≤P.n)
  rw [drop_n] at l
  have h := X.drop_le n
  have eq : f (a+1)-1+1=f (a+1) := by omega
  rw [←eq] at z
  have zn : (X.expand n).n+1≤(X.expand (n+1)).n := by
    rw [w.expand_n,w.expand_n,Nat.succ_mul];have := w.wpos;omega
  obtain ⟨Y,g,t,r⟩ := (z.span zn).reserve (mx.expand _) (by omega : f (a+1)-1≤(X.expand n).n)
    (Nat.lt_succ_self _)
  have pre : Pre X.drop (X.expand n) := by
    rw [←expand_zero];exact X.expand_pre (Nat.zero_le _)
  have b := X.expand_pre (Nat.le_succ n)
  have v := ((e.extend pre).pre (P.take_pre a)).join (Nat.le_of_lt a0)
  have u := ((e.extend pre).extend b).comp t.toEmb
  have pv : Pre (X.expand n) Y := by
    have q := t.eq.trans b.take_eq
    exact q ▸ Y.take_pre (X.expand n).n
  refine Weak.thenBelow ((v.combine (F:=id) (by rw [join_take];exact Emb.initial pv) u ?_ ?_).rank t.mp)
    (r.1.thenBelow (expand_below w.npos (n+1)))
  · intro i hi
    rw [retarget_old hi,Function.comp_apply,t.fix _ (by have := e.mono (by omega : i<a+1) a0;omega)]
    rfl
  intro _
  rw [Function.comp_apply]
  have y := t.gap;rw [eq] at y;exact y

end BM.Table
