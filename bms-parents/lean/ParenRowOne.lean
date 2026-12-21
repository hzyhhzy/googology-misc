import ParenSeriesLex
/-!
Transfer a first-row deletion from an ordinary witness to
the actual marked last column. Its first parent stays put.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

theorem Slot.first_slide (e : Slot X U a h (a+d) a) (ha : a < U.n) :
    Slide U X (a+1) d 1 := by
  have len := e.size
  refine ⟨Nat.succ_pos _,ha,by omega,?_,?_,?_,?_⟩
  · intro i r he
    rcases he with lo|⟨_,lt⟩
    · exact common_initial e.common (by omega) _
    rw [show r=0 by omega,base,base]
  · intro r hr
    rw [e.shift (Nat.lt_succ_self _) ha hr,move_lt (U.lt (Nat.succ_pos _) _)]
  · intro r hr;rw [show r=0 by omega];exact .base _ (by omega)
  intro i hi hu r
  by_cases hz : r=0
  · rw [hz,base,base,move_ge (by omega : a+1 ≤ i-1)];omega
  exact e.shift (by omega) hu (by omega)

theorem Slot.commonDrop (e : Slot X U a h (a+d) a) (q : Slot Y V a h (a+d) a)
    (c : Common X Y) : Common U V := by
  have h1 := e.size
  have h2 := q.size
  have hn := c.len
  refine ⟨by omega,?_⟩
  intro i hi r
  by_cases old : i ≤ a
  · rw [←common_initial e.common old,←common_initial q.common old,c.past (by omega : i < X.n)]
  by_cases zero : r=0
  · rw [zero,base,base]
  have eq := c.past (by omega : i+d < X.n) r
  rw [e.shift (by omega) (by omega) (by omega),q.shift (by omega) (by omega) (by omega)] at eq
  exact move_eq_iff.mp eq

theorem Slot.row_view (e : Slot X U a h (a+d) a) (q : Slot Y V a h (a+d) a)
    (c : Fall X Y) (ha : a < V.n) : TwinView X Y U V (a+1) d 1 := by
  have g := e.commonDrop q c.common
  exact ⟨e.first_slide (by rw [g.len];omega),q.first_slide ha,c,g,
    fun _ i hi => by rw [show i=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),
      base,base,c.size]⟩

theorem TwinView.absorber [R : Rank h] (w : TwinView X Y U V (a+1) d 1)
    (z : Sibling A V a) (st : A.Standard) (mx : X.Marked)
    (one : Y.p Y.n 1=X.p X.n 1) : Sibling A U a := by
  have n := w.agree.len
  have v := z.y.pos
  have f := w.same one.symm
  have first : ∀ i, i ≤ U.n → U.p i 1=V.p i 1 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with e|l
    · rw [e,f,n]
    exact w.agree.past l _
  have mp := w.left.source_mark mx
  have lt : A ≺ₗ U := by
    have c := z.desc.lex z.ne
    rcases w.above with e|l
    · rw [e];exact c
    exact c.trans l
  refine ⟨z.old.trans (w.agree.prefixEq (by omega)).symm,mp,?_,?_,?_,z.inside,
    mp.reaches st lt.asymm,Ne.symm lt.ne⟩
  · exact z.x
  · refine ⟨by omega,?_⟩
    have c := z.y.path
    rw [←n] at c
    exact c.same fun _ _ h => first _ h
  rw [first _ (by omega),z.first]

theorem TwinView.improve (w : TwinView X Y U V (a+1) d 1) (hd : 0 < d)
    (f : Diff Y V V.n r) : ∃ i, Diff X U U.n i := by
  have n := w.agree.len
  have g := w.left.len
  have h : Diff X V U.n r := by
    rw [←n] at f
    exact ⟨f.pos,by omega,f.right,fun _ hi _ =>
      (w.down.old (by omega) _).symm.trans (f.cols _ hi _),
      fun _ hi => (w.down.old (by omega) _).symm.trans (f.rows _ hi),
      by rw [←w.down.old (by omega : U.n < X.n)];exact f.lt⟩
  rcases w.above with e|l
  · rw [←e] at h;exact ⟨_,h⟩
  obtain ⟨_,b⟩ := w.agree.flip.diff l
  rw [←n] at b;exact ⟨_,h.aligned b⟩

end BM.Table
