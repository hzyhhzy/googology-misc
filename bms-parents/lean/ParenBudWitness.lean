import ParenDeepLate
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

/-- A later edge to u can supply the constant bud, with arbitrary
common changes to the entire preceding table. -/
theorem Pre.givesBud (e : Pre A B) (mb : B.Marked) (ua : u≤A.n)
    (m0 : 0<m) (hh : m≤h) (l : A.n<x) (n : x≤B.n) (hit : B.p x m=u) :
    Portable (A.bud u m) B A.n := by
  have ma := mb.pre e
  refine ⟨ma.bud ua hh,mb,(A.bud_pre u m).le,e.le,
    (A.bud_pre u m).take_eq.trans e.take_eq.symm,?_⟩
  intro X Y k f a b bg _ my
  have xn := a.len;rw [bud_n] at xn
  have d : x+k≤Y.n := by rw [b.len];omega
  have c : Chain Y m (x+k) (f u) := by
    rw [←hit,←b.outside l n m0];exact .one _ _ _
  have v : Emb (X.take (X.n-1)) Y id := by
    rw [show X.n-1=A.n+k by omega,bg];exact .initial (Y.take_pre _)
  have r := Emb.addTip (by omega : 0<X.n) (Nat.le_refl _) v
    (by simp only [id];omega : id (X.n-1)<x+k) d (by
      intro s hs
      rw [show X.n=A.n+1+k by omega,a.outside (by omega : A.n<A.n+1) (by rw [bud_n];omega) hs,
        bud_at ua hh hs]
      split
      · exact my.mono d c (by assumption)
      rw [a.zero];exact .zero _ _ _)
  rw [take_all _ (Nat.le_refl _)] at r;exact r.rank my

theorem CopyAt.givesBud (w : CopyAt A a 1) (ua : u<a)
    (av : a≤v) (vn : v≤A.n) (m0 : 0<m) (hh : m≤h) (hit : A.p v m=u) :
    Portable (A.bud u m) (A.fullCopy a 1 1) A.n := by
  have l := w.le
  apply w.pre.givesBud w.mark (by omega) m0 hh
    (by omega : A.n<v+(A.n+1-a)) (by rw [w.one.len];omega)
  rw [w.one.row av vn (by intros;omega),hit,move_lt ua]

end BM.Table
