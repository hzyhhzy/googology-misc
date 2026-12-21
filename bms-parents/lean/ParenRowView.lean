import ParenSlideTest
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem TwinView.fitAt (w : TwinView Z C U V a d s)
    (lp : 0<d) (hi : i≤a) (z : Fits Z C i) : Fits U V i := by
  rcases z with eq|⟨r,e⟩
  · exact .inl (w.agree.eq (fun _ _ => w.same (by rw [eq])))
  have limit : U.n=a → s≤r := by
    intro g
    by_cases h : r<s
    · have l := w.right.low h
      have p := w.agree.len
      have c := w.right.len
      have u := (l.next (by omega)).le
      have := e.right
      rw [show C.n=a+d by omega] at this
      omega
    omega
  have q := w.fixed limit
  have l : U.p U.n r=Z.p Z.n r :=
    (move_eq_iff (u:=a) (d:=d)).mp (by rw [←q.1,move_lt (Nat.lt_of_lt_of_le e.left hi)])
  have p : V.p V.n r=C.p C.n r :=
    (move_eq_iff (u:=a) (d:=d)).mp (by rw [←q.2,move_lt (Nat.lt_of_lt_of_le e.right hi)])
  refine .inr ⟨r,e.row,by rw [l];exact e.src,by rw [l];exact e.left,by rw [p];exact e.ref,
    by rw [p];exact e.right,fun _ h => w.same (e.low _ h)⟩

theorem GateSource.rowCritical (w : GateSource P x Y C G d) (hs : G.top=1) :
    TwinView (P.take x) C (P.rowFront x G d) (C.quotient G d) G.root (d*G.w) G.top := by
  have pos := w.stage.live.pos
  have c := (w.rowSeries hs).cut.row_view (w.stage.base.detach_sibling hs)
    (w.via.trans w.stage.steps) (by have := w.stage.base.extent.1;omega)
  rw [show G.root-1+1=G.root by omega,←hs] at c;exact c

theorem GateSource.rowView (w : GateSource P x Y C G d) (hs : G.top=1) :
    Projection (P.take x) (P.rowFront x G d) C G d := by
  have c := w.rowCritical hs
  have m := w.mp.take x
  refine ⟨w.stage.toOrbit,m,c.down,c.left.source_mark m,c.agree,c.above,?_,c.left.image⟩
  intro i r h
  rcases h with hi|⟨eq,e⟩
  · exact (c.left.old (.inl hi)).symm
  subst i
  have a := w.stage.live.pos
  by_cases z : r=0
  · rw [z,base,base]
  have hr : r=1 := by omega
  rw [hr,←c.left.high (Nat.le_of_eq hs),P.take_p w.endV,
    P.take_p (Nat.le_of_lt w.anchor),w.copied hs]

theorem Pilot.fitAt (w : Pilot Z C G d) (hi : i≤G.root) (z : Fits Z C i) :
    Fits (Z.quotient G d) (C.quotient G d) i := by
  rcases w.mode with ⟨p,_⟩|⟨_,e⟩
  · exact p.qfit hi z
  exact e.twin.fitAt (Nat.mul_pos e.pos e.live.wpos) hi z

end BM.Table
