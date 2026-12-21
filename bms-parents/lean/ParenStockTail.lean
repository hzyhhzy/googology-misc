import ParenShiftAnchor
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

/-- The path can end before the first column of the stored suffix.
The anchor itself may be farther to the right, provided the path
does not need to move its replacement. -/
theorem Live.stock (w : X.Live) (mx : X.Marked) (high : 1<X.top)
    (d : Detached P u m u) (up : 0<u)
    (e : Emb P X.drop g) (p : Emb (P.take u) X.drop f)
    (old : ∀ x, x<u → g x=f x) (way : Chain X.drop m (g u) (f u))
    (c : Chain X 1 X.n b) (l : f u<b) (b0 : b≤X.drop.n)
    (hit : u<P.n → b≤g (u+1)) (n : Nat) :
    (X.expand n).join P u f ≺ʳ X := by
  have z := w.rowOneReturn mx high c n
  have h := X.drop_le n
  have eq : b-1+1=b := by omega
  rw [←eq] at z
  have zn : (X.expand n).n+1≤(X.expand (n+1)).n := by
    rw [w.expand_n,w.expand_n,Nat.succ_mul];have := w.wpos;omega
  obtain ⟨Y,F,t,r⟩ := (z.span zn).reserve (mx.expand _) (by rw [drop_n] at b0;omega : b-1≤(X.expand n).n)
    (Nat.lt_succ_self _)
  have pre : Pre X.drop (X.expand n) := by
    rw [←expand_zero];exact X.expand_pre (Nat.zero_le _)
  have v := X.expand_pre (Nat.le_succ n)
  have pr := pre.trans v
  have pv : Pre (X.expand n) Y := by
    have q := t.eq.trans v.take_eq
    exact q ▸ Y.take_pre (X.expand n).n
  have w' := t.toEmb.path (Nat.le_trans (e.size d.le) pr.le) (way.pre pr (e.size d.le))
  rw [t.fix _ (by omega : f u≤b-1)] at w'
  obtain ⟨_,s⟩ := d.restore up ((e.extend pr).comp t.toEmb) (p.extend pre) pv (by
    intro x hx
    have u0 : u≤(P.take u).n := by rw [take_n];have := d.le;omega
    rw [Function.comp_apply,old _ hx,t.fix _ (by have := p.mono hx u0;omega)])
    w' t.mp (by
      intro hu
      have := hit hu
      exact t.hit_before (by omega) (Nat.le_trans (e.size hu) pr.le))
  exact (s.rank t.mp).thenBelow (r.1.thenBelow (expand_below w.npos (n+1)))

omit R in
theorem Slot.veneer (w : Slot X Y u m i u) (p : Emb (Y.take u) B f)
    (my : Y.Marked) (mb : B.Marked) (e : Pre P X) (l : i≤P.n) :
    ∃ V, Veneer P B V i f ∧ Pre V (B.join Y u f) := by
  let Z := B.join Y u f
  have v := Veneer.join p w.ge my mb
  have h := w.size
  have le := e.le
  have q : B.n+(P.n-i)≤Z.n := by unfold Z;rw [join_n];omega
  have z := Z.take_pre (B.n+(P.n-i))
  refine ⟨_,⟨?_,v.marked.pre z,Nat.min_eq_left q,?_⟩,z⟩
  · have a := v.pre
    have t := take_pre_of_le Z (Nat.le_add_right B.n (P.n-i))
    have eq : Z.take B.n=B := a.take_eq
    rw [eq] at t;exact t
  intro a r ha hn hr
  rw [Z.take_p (by omega : B.n+a≤B.n+(P.n-i)),v.row ha (by omega) hr,e.eq hn]
  rcases w.tail ha (by omega) r hr with ⟨e,b⟩|⟨x,xx,ex,ey⟩
  · rw [←e,retarget_old b.le,retarget_old (Nat.le_trans b.le w.left)]
  rw [ex,ey,retarget_next xx,retarget_next xx]

end BM.Table
