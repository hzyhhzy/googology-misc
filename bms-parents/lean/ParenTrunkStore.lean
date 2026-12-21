import ParenCoilCover
/-!
A prefix ending just before a connected suffix can hold
arbitrarily many old periods. This works for both repeat
commands and higher returns, including one-column tails.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

theorem Live.retained (l : P.Live) (mp : P.Marked) (k : Nat) (an : a<P.n)
    (c : Chain P 1 P.n (a+1)) : Stored P a (P.expand k) := by
  have y := l.coil_emb mp k
  have b := l.coil_pre k an
  have z := l.coil_n k
  have cm := l.coil_mark mp k
  have cp := l.coil_live k
  have e := (P.expand k).insert_pre P a
  have s := (insert_slot b (Nat.le_of_lt an)).back
  have lt : (P.expand k).n<(P.coil k).n := by
    rw [←l.coil_drop,drop_n];have := cp.npos;omega
  have la : a≤(P.expand k).n := by rw [l.expand_n];omega
  refine ⟨b,mp.expand _,Weak.trans ?_ (l.coil_eq k).1⟩
  rcases Nat.eq_or_lt_of_le (show a+1≤P.n by omega) with eq|g
  · refine (s.restore ?_ y ?_ ?_).rank cm
    · rw [e.take_eq,←l.coil_drop]
      exact take_pre _ _
    · intro i hi
      rw [move_lt (by omega : i<a+1),move_lt (by omega : i<P.n)]
    intro _
    rw [eq,move_self,←z]
    exact lt
  have chain := y.path (Nat.le_refl _) c
  rw [move_self,←z,move_lt g] at chain
  obtain ⟨A,f,v,r⟩ := (chain.span (Nat.le_refl _)).reserve cm la lt
  apply Weak.trans _ r.1
  refine (s.restore ?_ (y.comp v.toEmb) ?_ ?_).rank v.mp
  · rw [e.take_eq]
    have bg := v.eq
    rw [←l.coil_drop,drop_n] at bg
    rw [←l.coil_drop,←show A.take ((P.coil k).n-1)=(P.coil k).drop from bg]
    exact take_pre _ _
  · intro i hi
    rw [Function.comp_apply,move_lt (by omega : i<a+1),move_lt (by omega : i<P.n),v.fix _ hi]
  intro _
  rw [Function.comp_apply,move_lt g];exact v.gap

theorem Trunk.store (w : Trunk X n u m) (k : Nat) : Stored X (n-1) (X.expand k) := by
  have := w.lt;have := w.start
  exact w.live.retained w.mx k (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1≤n)];exact w.path w.start (Nat.le_refl _))

theorem Stored.desc (w : Stored P a X) (mp : P.Marked) (hi : a≤P.n) (d : Desc X Y)
    (hy : Pre (P.take a) Y) : Stored P a Y := by
  have my := w.mark.desc d
  have sx := insert_slot w.pre hi
  have sy := insert_slot hy hi
  have ax := (w.pre.le)
  have ay := hy.le
  rw [take_n,Nat.min_eq_left hi] at ax ay
  refine ⟨hy,my,Weak.trans ?_ w.rank⟩
  apply (sy.trans sx.flip).transport (insert_marked hy hi my mp)
    (insert_marked w.pre hi w.mark mp) (X:=Y) (Y:=X) (t:=a) (f:=id) (g:=id)
  · rw [(Y.insert_pre P a).take_eq];exact .id _ ay
  · rw [(X.insert_pre P a).take_eq];exact .id _ ax
  · have b := w.pre.take_eq
    have c := hy.take_eq
    rw [take_n,Nat.min_eq_left hi] at b c
    exact c.trans b.symm
  · exact fun _ _ => rfl
  · exact w.mark
  exact d

end BM.Table
