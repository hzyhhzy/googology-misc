import ParenReadCopy
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

/-- Temporary columns after the replacement need not be detached.
A late cut can use just the initial replacement on the right. -/
theorem Piece.reinforced (p : Piece P m t u i P.n d y z s)
    (w : Context P X m t u i) (v : Replacement P A m u i)
    (e : Pre A B) (mb : B.Marked) (base : RouteBound P B m u i) :
    X ≼ʳ (X.stitch A P.n).stitch B A.n := by
  let Y := X.stitch A P.n
  have h := w.change v
  have ui := w.ui
  have a := p.ground.gap p.src ui
  have b := p.lt
  have c := v.before.le
  rw [w.live.n] at c
  have lb := Nat.le_trans c e.le
  have r : Chart (P.capAt P.n m u) (P.capAt P.n m u) (P.child u P.n-1) 0 id :=
    ⟨Rebase.id _ (by rw [p.endCap.n];omega),fun _ _ => rfl⟩
  have l : Chart B B (P.child u P.n-1) 0 id :=
    ⟨Rebase.id _ (by omega),fun _ _ => rfl⟩
  have f := w.front.take_eq
  rw [p.endCap.n] at f
  have s0 := (X.stitch_pre A P.n).insertSlot e
  have j : Joint (routeRule P B m u i) X (Y.stitch B A.n) i m P.n B.n 0 := by
    refine ⟨h.joined s0,w.mx,s0.marked (w.marked v) (by rw [(Y.stitch_pre B A.n).take_eq];exact mb),s0.le,?_⟩
    rw [Nat.add_zero,Nat.add_zero,f,(Y.stitch_pre B A.n).take_eq]
    exact ⟨rfl,0,id,rfl,r.position a (by rw [p.endCap.n];omega) m,l.position a lb m,.inl ⟨r,l⟩⟩
  apply j.guarded.keepRank (p.lifts ui B)
  intro U V b row x y n pair mu mv _ data
  obtain ⟨rfl,k,F,rfl,left,right,z⟩ := data
  rcases z with ⟨p0,q0⟩|⟨g,old⟩
  · exact base (.empty left.target right.target (fun {_ _} z => pair.fixed z)) mu mv p0 q0
  have rt := right.restrict e c
  have sub : Hinge U (V.take (A.n+k)) (i+k) row U.n (V.take (A.n+k)).n := by
    refine .empty left.target rt.target ?_
    intro j r z
    rw [V.take_p (by have := z.le;omega : j≤A.n+k),pair.fixed z]
  exact (p.savedBound ui v sub mu left rt old).trans (V.desc_take _).weak

end BM.Table
