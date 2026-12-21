import ParenFollow
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

theorem Piece.contextLower (w : Piece P m t u i P.n d y z s) (v : Context P X m t u i)
    (use : Receipt X a r P.n n) (fit : P.n+n≤X.n)
    (ua : u≤a) (ai : a≤i) (first : u<a → r=1) (hi : u=a → m<r) (rh : r≤h) :
    X.stitch (P.prolong m t u d z s (P.capAt i m u)) P.n ≼ʳ X := by
  have c := v.live
  have b := v.endCap
  let L := P.prolong m t u d z s (P.capAt P.n m u)
  have xl : Pre (P.capAt P.n m u) L := (P.actualTree m t u d z s).stitch_pre _ _
  have rep := w.replacement v.ui
  have cp : CopyAt (P.capAt P.n m u) a r := ⟨b.mark,use.pos,by rw [b.n];exact use.left,use.row,rh⟩
  have use0 : Receipt X a r (P.capAt P.n m u).n n := by rw [b.n];exact use
  have rk := w.furnish v.ui ua ai first hi cp
  have rk' : Portable L ((P.capAt P.n m u).fullCopy a r 1) (P.capAt P.n m u).n :=
    by rw [b.n];exact rk
  have val := use0.supply v.front cp v.mx (by rw [b.n];exact fit) xl rk'
  have pair := w.prolongPair v
  have y := X.stitch_pre L P.n
  have l0 := v.front.insertSlot xl
  rw [b.n] at val l0
  have det := l0.narrow v.det
  have e := (v.change rep).flip.trans det.flip.hinge
  have pr := X.stitch_pre (P.prolong m t u d z s (P.capAt i m u)) P.n
  have g := pair.paste pr y e
  have new : Context P (X.stitch L P.n) m t u i :=
    ⟨v.toRoute,v.pt,v.ui,v.lastLt,xl.trans y,
      l0.marked v.mx (by rw [y.take_eq];exact rk.mx),g.flip.detached⟩
  exact (new.shortBound g (rep.before.trans pr)).trans val.1

theorem Context.bare (v : Context P X m t u i) :
    X.stitch (P.capAt i m u) P.n ≼ʳ X :=
  v.shortBound v.shortHinge (X.stitch_pre _ _)

/-- The continuation has a direct edge into the interval (u,i]. -/
def UsesAfter (X : Table h) (u i p : Nat) : Prop :=
  ∃ x r, p<x ∧ x≤X.n ∧ 0<r ∧ u<X.p x r ∧ X.p x r≤i

omit R in
theorem UsesAfter.first (v : UsesAfter X u i p) (mx : X.Marked) (ip : i≤p)
    (wall : Wall X i p) :
    ∃ x, p<x ∧ x≤X.n ∧ u<X.p x 1 ∧ X.p x 1≤i := by
  obtain ⟨x,r,hx,hn,hr,l,e⟩ := v
  obtain ⟨j,c,hj,hp,d⟩ := (mx.first hn hr).crossed (by omega : X.p x r<p+1) (by omega)
  have t := c.le
  have k := d.le
  exact ⟨j,by omega,by omega,by omega,wall.edge (by omega) (by omega) (by omega)⟩

end BM.Table
