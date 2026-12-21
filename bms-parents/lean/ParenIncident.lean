import ParenFringeCut
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure Incident (P : Table h) (i s u v : Nat) : Prop extends LastSpan P i s u v where
  high : 1<s
  low : P.control v≤s
  back : P.p v (P.control v)=i
  pos : 0<P.control v

theorem Incident.clean (e : Incident P i s u v) (b : Watch P i t) (l : t≤u) :
    Interior P i u v := b.ending e.high l e.toLastSpan e.low e.back e.pos

theorem Incident.calm (e : Incident P i s u v) (b : Watch P i t) (l : t≤u)
    (hx : u<x) (n : x≤v) : Calm P i x :=
  (e.clean b l).calm e.left hx n e.right.le

theorem LastSpan.noEarlier (e : LastSpan P i s u v) (w : Wall P i d) (l : d<v) :
    ¬Capped P i s d := by
  intro c
  obtain ⟨x,r,h,n,m,t⟩ := e.hit
  have a : d≤u := Nat.le_of_not_gt (fun g => Nat.not_le_of_lt l (e.span.force w e.left.base g))
  exact c (by omega : d<x) (Nat.le_trans n e.right.le) m t

theorem Incident.locate (w : Wall P i v) (l : i<v) (hs : 1<s) (c : Capped P i s v)
    (low : P.control v≤s) (back : P.p v (P.control v)=i) (pos : 0<P.control v)
    (last : ¬Capped P i s (P.prevWall i v)) :
    Incident P i s (P.prevWall i v) v := by
  obtain ⟨h,a⟩ := P.prevWall_spec l w.le
  refine ⟨⟨a,w,between_walls a w h ?_,?_,c⟩,hs,low,back,pos⟩
  · intro y hy e b
    exact Nat.not_le_of_lt hy (prevWall_ge b e)
  apply Classical.byContradiction
  intro no
  apply last
  intro y r hy n hr eq
  by_cases e : y≤v
  · exact no ⟨y,r,hy,e,hr,eq⟩
  exact c (by omega) n hr eq

/-- Earlier walls remain walls. If the last use was already
behind a cut in the replaced part, it still ends before the
unchanged suffix. -/
structure History (P Q : Table h) (a b p q i t : Nat) : Prop extends Fringe P Q a b p q where
  root : Wall P i t
  before : t≤a
  retain : ∀ ⦃d⦄, t≤d → d≤a → Wall P i d → Wall Q i d
  quiet : ∀ ⦃s⦄, 0<s → Capped P i s t → Capped Q i s t
  bound : ∀ ⦃s d⦄, 1<s → t≤d → d≤p → Wall P i d → Capped P i s d →
    ∃ l, l≤q ∧ Wall Q i l ∧ Capped Q i s l

end BM.Table
