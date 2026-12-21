import ParenFold
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Fold.pre (w : Fold P a m q p f) (v : Pre Q P) (l : p≤Q.n) :
    Fold Q a m q p f := by
  refine ⟨w.left,w.right,l,w.start,w.stop,w.mono,?_⟩
  intro i r h hp hr
  rw [v.eq (Nat.le_trans hp l)]
  have b := Nat.le_trans (w.stop h hp) (Nat.le_trans w.right l)
  exact (w.edge h hp hr).imp (fun z => ⟨z.1,z.2.cut v b⟩) (fun z => ⟨z.1,z.2.cut v b⟩)

theorem Fold.extend (w : Fold P a m q p f) (v : Pre P Q) :
    Fold Q a m q p f := by
  refine ⟨w.left,w.right,Nat.le_trans w.bound v.le,w.start,w.stop,w.mono,?_⟩
  intro i r h hp hr
  rw [←v.eq (Nat.le_trans hp w.bound)]
  have b := Nat.le_trans (w.stop h hp) (Nat.le_trans w.right w.bound)
  exact (w.edge h hp hr).imp (fun z => ⟨z.1,z.2.pre v b⟩) (fun z => ⟨z.1,z.2.pre v b⟩)

/-- The first incoming edge of height m. Its predecessors in
the continuation can go back across a seam at that height. -/
structure Receipt (Q : Table h) (a m q z : Nat) : Prop where
  pos : 0<a
  left : a≤q
  row : 0<m
  gap : 0<z
  free : ∀ ⦃i r⦄, q<i → i<q+z → 0<r → Q.p i r≤q → Safe a (m-1) r (Q.p i r)
  low : ∀ ⦃r⦄, 0<r → r<m → Q.p (q+z) r≤q → Q.p (q+z) r≤a
  use : Q.p (q+z) m=a

theorem Receipt.raise (w : Receipt Q a m q z) (v : Slide Q V u d s)
    (uq : u≤q) (fit : q+z≤Q.n) : Receipt V (move u d a) m (q+d) z := by
  have g := w.gap
  have aq := w.left
  refine ⟨by have := w.pos;unfold move;split <;> omega,
    by unfold move;split <;> omega,w.row,g,?_,?_,?_⟩
  · intro i r h lo hr b
    have t := v.copy (by omega : u<i-d) (by omega) r
    rw [Nat.sub_add_cancel (by omega : d≤i)] at t
    rw [t] at b ⊢
    have h' := w.free (by omega : q<i-d) (by omega) hr (by unfold move at b;split at b <;> omega)
    rcases h' with l|⟨e,u0⟩
    · exact .inl (move_mono l)
    rw [e];exact .inr ⟨rfl,u0.imp_left (fun eq => by rw [←e,eq,move_lt v.pos])⟩
  · intro r hr hm b
    rw [show q+d+z=q+z+d by omega,v.copy (by omega : u<q+z) fit] at b ⊢
    have y := w.low hr hm (by unfold move at b;split at b <;> omega)
    unfold move;split <;> split <;> omega
  rw [show q+d+z=q+z+d by omega,v.copy (by omega : u<q+z) fit,w.use]

theorem Receipt.pre (w : Receipt Q a m q z) (e : Pre V Q) (l : q+z≤V.n) :
    Receipt V a m q z := by
  refine ⟨w.pos,w.left,w.row,w.gap,?_,?_,by rw [e.eq l,w.use]⟩
  · intro i r h lo hr b
    rw [e.eq (by omega : i≤V.n)] at b ⊢
    exact w.free h lo hr b
  intro r hr hm b
  rw [e.eq l] at b ⊢;exact w.low hr hm b

def foldRule : Rule h := fun P Q c s p q z =>
  c=q ∧ s=h ∧ ∃ a m f, Fold P a m q p f ∧ Receipt Q a m q z

theorem fold_lifts : Lifts (foldRule (h:=h)) := by
  intro P Q U V c s p q z u d j _ _ _ len data safe _ _ lp lq _ _ _
  obtain ⟨rfl,rfl,a,m,f,w,e⟩ := data
  obtain ⟨F,k⟩ := w.slide lp safe.le
  exact ⟨rfl,rfl,_,_,_,k,e.raise lq safe.le (Nat.le_of_eq len.symm)⟩

theorem Fold.guard (w : Fold P a m q p f) (b : Receipt Q a m q z)
    (slot : Slot P Q q h p q) (mp : P.Marked) (mq : Q.Marked) (fit : q+z≤Q.n) :
    Guard foldRule P Q q h p q z :=
  ⟨slot,mp,mq,fit,rfl,rfl,_,_,_,w.pre (P.take_pre _)
    (by rw [take_n];have := w.bound;omega),b.pre (Q.take_pre _) (Nat.le_of_eq (Nat.min_eq_left fit).symm)⟩

theorem Receipt.live (w : Receipt Q a m q z) (e : Q.n=q+z) : m≤Q.top :=
  Nat.le_of_not_gt (fun h => by have u := Q.top_zero h;rw [e,w.use] at u;have := w.pos;omega)

end BM.Table
