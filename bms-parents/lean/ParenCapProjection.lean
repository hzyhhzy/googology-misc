import ParenTransplant
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {F G' : Nat → Nat}

theorem HeldTail.read (w : HeldTail A Y u m i b F g)
    (e : Hinge X Y b m p q) (high : 1<m) (ua : u≤A.n) :
    HeldTail A X u m i b F g := by
  have l := w.earlier
  have y := w.emb.weak ua (Nat.le_refl _)
  have c := w.way.le
  have ex := Nat.le_trans e.left e.le
  have ey := Nat.le_trans e.right e.ge
  have v : Pre (Y.take (b-1)) X :=
    .by_take (take_same _ (by omega) (by omega) (fun _ hx r => (e.past (by omega) r).symm))
  refine ⟨(w.emb.cut (Y.take_pre _) (by rw [take_n];omega)).extend v,
    (w.front.cut (Y.take_pre _) (by rw [take_n,Nat.min_eq_left ua,take_n];omega)).extend v,
    w.earlier,w.old,w.way.same (fun _ _ hx => e.past (by omega) _),?_⟩
  obtain ⟨a,i,j,t,k⟩ := w.cross
  exact ⟨a,i,j,t.same (fun _ _ hx => e.same hx high),k⟩

theorem Slide.touchAnchor (w : Slide X Y a d s) (l : u≤a) (hi : u=a → m<s) :
    Chain Y m (move a d u) u := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst u;rw [move_self];exact w.low (hi rfl)
  rw [move_lt e];exact .refl _

variable [R : Rank h]

theorem Slide.projectCap (w : Slide X Y a d s)
    (c : Crown X b m u) (v : Crown Y (b+d) m u)
    (ua : u≤a) (hi : u=a → m<s) (l : a<b) :
    X.capAt b m u ≼ʳ Y.capAt (b+d) m u := by
  have path : Chain (Y.capAt (b+d) m u) m (move a d u) u :=
    (w.touchAnchor ua hi).same (fun _ _ hx => v.prior (by have := move_high a d u;omega) _)
  have app : Approach (X.capAt b m u) (Y.capAt (b+d) m u) u m (move a d) := by
    refine ⟨c.pos,by rw [c.n];exact c.lt,by rw [c.n,v.n,move_ge (Nat.le_of_lt l)];omega,
      fun _ _ h _ => move_mono h,fun {_} h => move_lt (by omega) _,?_,?_⟩
    · intro r hr
      exact v.mark.mono (by rw [v.n];have := move_high a d u;omega) path (Nat.le_of_lt hr)
    intro x r hx hr h
    rw [c.n] at hx h
    rcases Nat.eq_or_lt_of_le hx with e|e
    · subst x
      rw [move_ge (Nat.le_of_lt l),c.beforeRow (h rfl),←w.copy l c.le,←v.beforeRow (h rfl)]
      exact .one _ _ _
    rw [c.prior e]
    exact (w.emb.edge (Nat.le_trans hx c.le) r hr).same fun _ _ ha =>
      v.prior (by have := move_high a d x;omega) _
  apply app.project v.mark c.top c.root path
  rw [c.n,move_ge (Nat.le_of_lt l)]
  apply Chain.step;rw [v.hit];exact .refl _

theorem Crown.underEdge (c : Crown X b m u)
    (e : Hinge X Y b m p q) (my : Y.Marked)
    (l : Chain Y m b u) : X.capAt b m u ≼ʳ Y := by
  have up : Emb (X.capAt b m u) Y id := by
    refine ⟨rfl,by rw [c.n];exact Nat.le_trans e.right e.ge,fun h _ => h,?_⟩
    intro x hx r hr
    rw [c.n] at hx
    simp only [id]
    rcases Nat.eq_or_lt_of_le hx with he|he
    · subst x
      rcases Nat.lt_trichotomy r m with a|a|a
      · rw [c.beforeRow a,e.same (Nat.le_refl _) a];exact .one _ _ _
      · subst r;rw [c.hit];exact l
      rw [c.above a];exact .zero _ _ _
    rw [c.prior he,e.past he];exact .one _ _ _
  exact up.rank my

end BM.Table
