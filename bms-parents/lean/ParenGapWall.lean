import ParenRepairGap
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace RepairGap
variable (w : RepairGap P U Q x j b p l f)
include w

theorem crossing : ∃ y, x<y ∧ y≤P.n ∧ b≤P.p y 1 ∧ P.p y 1<x := by
  have := w.bx;have := w.jb;have n := w.le
  apply Classical.byContradiction
  intro bad
  apply w.noWall (by omega : b≤x-1) (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro y hy yn e
  by_cases eq : x=y
  · rw [←eq];exact w.left
  exact w.firstCut.2.2.edge (by omega) yn (by
    by_cases a : b≤P.p y 1
    · exact False.elim (bad ⟨y,by omega,yn,a,by omega⟩)
    omega)

theorem side (ij : i≤j) (z : Wall P i d) : d<b ∨ x<d := by
  have := w.jb
  rcases Nat.lt_trichotomy d x with e|e|e
  · exact .inl (Nat.lt_of_not_ge (fun h => w.noWall h e (z.mono ij (by omega))))
  · obtain ⟨y,hy,yn,g,k⟩ := w.crossing
    have := z.edge (by omega) yn (by omega)
    omega
  exact .inr e

theorem used : ∃ y, p<y ∧ y≤P.n ∧ P.p y 1=b := by
  have := w.jb;have := w.bp
  apply Classical.byContradiction
  intro bad
  apply w.noWall w.bp w.px
  refine ⟨by omega,w.aim.le,?_⟩
  intro y h n e
  have := w.seg.left.edge h n e
  by_cases eq : P.p y 1=b
  · exact False.elim (bad ⟨y,h,n,eq⟩)
  exact w.firstCut.2.2.edge (by omega) n (by omega)

theorem close (ij : i≤j) (jd : j<d) (dp : d≤p) (wall : Wall P i d)
    (hs : 0<s) (cap : Capped P i s d) : Wall Q i j ∧ Capped Q i s j := by
  have := w.px;have := w.left;have := w.fringe.size
  constructor
  · refine ⟨ij,by have := w.bound;omega,?_⟩
    intro y hy yn e
    by_cases eq : y=j+1
    · rw [eq,w.hit];exact wall.edge (by omega) w.le (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hy
    have g := (w.fringe.eq (w.fringe.edge (by omega) yn (by omega : 0<1)) (.fixed e)).mpr rfl
    rw [←g];exact wall.edge (by omega) (by omega) (by omega)
  intro y r hy yn hr eq
  by_cases l : y=j+1
  · rw [l,w.high (by omega)] at eq
    have h := wall.edge (by omega) w.le (by omega)
    have := w.vx;omega
  exact w.fringe.later ij d dp cap (by omega) yn hr eq

theorem history (z : Bed P i t) (tj : t≤j) : History P Q j b p (j+1) i t := by
  apply w.fringe.history w.prov z.pos z.wall tj
  intro d s jd _ dp v hs c
  have e := w.close (Nat.le_trans z.base tj) jd dp v (by omega) c
  exact ⟨j,by omega,e⟩

end RepairGap

end BM.Table
