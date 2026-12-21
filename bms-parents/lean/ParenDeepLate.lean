import ParenReinforced
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Piece.storedWay [R : Rank h] (p : Piece P m t u i P.n d y z s) (ui : u<i)
    (e : Pre (P.capAt i m u) A) :
    Chain A 1 i (P.child u P.n) := by
  have c := p.ground.origin p.src ui
  apply Chain.same (p.stemTo ui)
  intro x _ hx
  rw [←e.eq (by rw [c.n];exact hx : x≤(P.capAt i m u).n),
    p.endCap.prior (Nat.lt_of_le_of_lt hx p.lt)]
  rcases Nat.eq_or_lt_of_le hx with eq|l
  · subst x;exact c.beforeRow p.high
  exact c.prior l _

variable [R : Rank h]

theorem Piece.lateBound (p : Piece P m t u i P.n d y z s) (ui : u<i) (tu : t<u)
    (v : Replacement P A m u i) (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i)
    (w : CopyAt A a 1) (late : P.child u P.n<a) (ai : a≤i) :
    RouteBound P (A.fullCopy a 1 1) m u i := by
  intro X V k f e mx mv x r
  have h := p.ground.gap p.src ui
  have i0 := v.before.le
  rw [(p.ground.origin p.src ui).n] at i0
  have ap := w.le
  have Y := r.restrict w.pre (by omega)
  have left := x.position h (by rw [p.endCap.n];exact Nat.le_of_lt p.lt) m
  have right := Y.position h i0 m
  have cut : Hinge X (V.take (A.n+k)) (i+k) m X.n (V.take (A.n+k)).n := by
    refine .empty left.target right.target ?_
    intro j r z
    rw [V.take_p (by have := z.le;omega : j≤A.n+k),e.fixed z]
  have sl := w.one.readCopy w.pre (r.position (by omega) (Nat.le_trans ap w.pre.le) 1)
    (by omega) (Nat.zero_lt_succ _)
  have ab : a+k≤i+k := by omega
  have uv := p.child.gt
  have va : f (P.child u P.n)<a+k := by rw [Y.shift (by omega : P.child u P.n-1<P.child u P.n)];omega
  have u0 : f u<f (P.child u P.n) := Y.mono uv (by omega)
  apply p.chargedBound (g:=f) ui tu v slot cut mx mv left right sl (by omega) ab
    (by omega) (by intros;rfl)
  have len := r.shift (by omega : P.child u P.n-1<A.n)
  have path := Y.path i0 (p.storedWay ui v.before)
  rw [right.atEnd] at path
  have ch := sl.returnPath right.target path (Nat.le_of_lt va) (by omega)
  rw [move_ge ab,Nat.add_assoc] at ch
  refine ⟨r.toEmb.pre w.pre,(r.toEmb.pre w.pre).pre (A.take_pre _),by omega,
    fun _ _ => rfl,.refl _,_,u0,by omega,ch,?_⟩
  intro q
  exact Y.weak (by omega) q

end BM.Table
