import ParenDoubleCopy
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

theorem Piece.doubleBound (p : Piece P m t u i P.n d y z s) (ui : u<i) (tu : t<u)
    (v : Replacement P A m u i) (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i)
    (e : Hinge X Y (i+k) m X.n Y.n) (mx : X.Marked) (mv : V.Marked)
    (x : Positioned (P.capAt P.n m u) X i m k f) (l : Positioned A Y i m k f)
    (b : DoubleCopy Y V (f u) r c n) (high : m<r) : X ≼ʳ V := by
  have h := p.high
  have fu := l.mono ui l.source
  rw [l.atEnd] at fu
  apply p.chargedBound (g:=move (f u) n ∘ f) ui tu v slot e mx mv x l b.slide
    (Nat.le_refl _) (Nat.le_of_lt fu) (by intros;omega) (by intros;omega)
  have c0 := p.ground.origin p.src ui
  have way : Chain A 1 i u := by
    have t := p.mp.mono p.src.2.1.le (p.fromU p.src) (by omega : 1≤m-1)
    apply t.same
    intro j _ hj
    rw [←v.before.eq (by rw [c0.n];exact hj : j≤(P.capAt i m u).n)]
    rcases Nat.eq_or_lt_of_le hj with e|g
    · subst j;exact c0.beforeRow h
    exact c0.prior g _
  have chain := b.slide.emb.path (l.size l.source) (l.path l.source way)
  rw [l.atEnd,move_ge (Nat.le_of_lt fu),move_self,Nat.add_assoc] at chain
  have y := b.apart
  have iy := l.target
  have pos := b.positive
  refine ⟨l.toEmb.comp b.middle,(l.toEmb.pre (A.take_pre _)).extend b.pre,?_,?_,?_,
    _,by omega,by omega,chain.trans b.path,?_⟩
  · exact Nat.lt_of_le_of_lt (move_high _ _ _) (by have := l.bound;omega)
  · intro j hj
    exact move_lt (l.mono hj (by have := l.source;omega)) _
  · rw [Function.comp_apply,move_self];exact b.low high
  intro q
  have l' := l.mono (by omega : u<i+1) q
  rw [Function.comp_apply,move_ge (Nat.le_of_lt l')];omega

omit R in
theorem Chart.bud (e : Chart (A.bud u r) V a k f) (l : a≤A.n)
    (hu : u≤A.n) (hh : r≤h) :
    V=(V.take (A.n+k)).bud (f u) r := by
  have x := e.restrict (A.bud_pre _ _) l
  have n := e.len;rw [bud_n] at n
  refine Table.ext (by rw [bud_n,x.len];omega) ?_
  intro i _ hi j hr _
  by_cases old : i≤A.n+k
  · rw [←((V.take (A.n+k)).bud_pre (f u) r).eq (by rw [x.len];exact old : i≤(V.take (A.n+k)).n),
      V.take_p old]
  rw [show i=A.n+1+k by omega,e.outside (by omega : a<A.n+1) (by rw [bud_n];omega) hr,
    bud_at hu hh hr,show A.n+1+k=(V.take (A.n+k)).n+1 by rw [x.len];omega,
    bud_at (x.size hu) hh hr]
  split
  · rfl
  exact e.zero

end BM.Table
