import ParenCapProjection
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

theorem Piece.chargedBound (p : Piece P m t u i P.n d y z s) (ui : u<i) (tu : t<u)
    (v : Replacement P A m u i) (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i)
    (e : Hinge X Y (i+k) m X.n Y.n) (mx : X.Marked) (mv : V.Marked)
    (x : Positioned (P.capAt P.n m u) X i m k f) (l : Positioned A Y i m k f)
    (sl : Slide Y V a c r) (fa : f u≤a) (ai : a≤i+k)
    (high : f u=a → m<r) (low : a=i+k → r=1)
    (saved : HeldTail A V u m i (i+(k+c)) f g) : X ≼ʳ V := by
  have ip := p.lt
  obtain ⟨Q,q,eq,dr⟩ := p.uncap (Nat.le_of_lt ui) ip x.toChart mx
  have len := q.chart.len
  have xn := x.len;rw [p.endCap.n] at xn
  have bg : X.take (i+k)=Q.take (i+k) := by
    change X.take (X.n-1)=Q.take (Q.n-1) at dr
    rw [xn,len] at dr
    exact same_pre dr (by omega)
  have pos : Positioned P Q i m k f :=
    ⟨q.chart,x.atEnd,fun {_} h hr => by
      rw [←common_initial bg (Nat.le_refl _),x.highRow h hr,p.endCap.prior ip]⟩
  have h := p.high
  have e' : Hinge Q Y (i+k) m Q.n Y.n :=
    .empty pos.target l.target (fun {_ _} t => (common_initial bg t.le _).symm.trans (e.fixed t))
  obtain ⟨U,b,mu,j⟩ := sl.transplant q.mq mv e' h ai low
  rw [Nat.add_assoc] at j
  have a0 := v.before.le
  have c0 := p.ground.origin p.src ui
  rw [c0.n] at a0
  have w : Charged P U A m t u i (k+c) (move a c ∘ f) f g := by
    refine ⟨p.toRoute,pos.slid b (by have := sl.pos;unfold Safe;omega),mu,p.src,ui,ip,tu,v,?_,
      b.touchAnchor fa high,saved.read j h (by omega)⟩
    intro z hz;exact move_lt (Nat.lt_of_lt_of_le (pos.mono hz (by omega)) fa) _
  have edge : Chain V m (i+(k+c)) (f u) := by
    apply Chain.step
    rw [←Nat.add_assoc,sl.row ai l.target (by intro _;have := low (by omega);omega),
      l.highRow (Nat.le_refl _) p.row,←v.before.eq (Nat.le_of_eq c0.n.symm),c0.hit]
    exact sl.touchAnchor fa high
  rw [←eq]
  have full := w.full
  rw [←Nat.add_assoc] at full
  have rank := b.projectCap (q.crown p.last p.length ip) full fa high (by omega)
  rw [Nat.add_assoc] at rank
  exact rank.trans ((w.upper p slot).trans (w.sh.underEdge j mv edge))

end BM.Table
