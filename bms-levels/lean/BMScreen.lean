import BMErase
/-! An endpoint can be checked after one lowering if its root remains
inside the local part. Otherwise any positive external row suffices as
the beginning of a suffix to clear. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


def Boundary (P : Table h) (i : Nat) : Prop :=
  (P.Live ∧ i ≤ P.root ∧ Ordered P.lower i) ∨
  ∃ r, 0 < r ∧ 0 < P.p P.n r ∧ P.p P.n r < i ∧ Ordered (P.erase r) i

def Screen (P : Table h) (i t : Nat) : Prop :=
  i < t → Ordered (P.take t).drop i ∧ Boundary (P.take t) i

theorem Ordered.raise (w : Ordered P i) (e : i ≤ j) : Ordered P j :=
  fun _ _ _ h => w (Nat.le_trans e h)

theorem erase_eq (c : Common P Q) (hr : 0 < r)
    (lo : ∀ j, j < r → P.p P.n j = Q.p Q.n j) : P.erase r = Q.erase r := by
  apply Table.ext (by rw [erase_n,erase_n,c.len])
  intro i _ hi j _ _
  rw [erase_n] at hi
  rcases Nat.eq_or_lt_of_le hi with e|lt
  · subst i
    rcases Nat.lt_or_ge j r with less|ge
    · rw [P.erase_below (Nat.le_refl _) (.inr less),lo j less,c.len,
        Q.erase_below (Nat.le_refl _) (.inr less)]
    rw [P.erase_above hr ge,c.len,Q.erase_above hr ge]
  rw [P.erase_below hi (.inl lt),c.past lt,Q.erase_below (by rw [←c.len];omega : i ≤ Q.n)
    (.inl (by rw [←c.len];omega))]

theorem OutAt.screen (v : OutAt P Q i r) (c : Common P Q) (l : Q.Live)
    (ord : Ordered Q.lower i) : Boundary P i := by
  have h : r ≤ Q.top := by
    by_cases e : Q.top < r
    · have z := v.ref;rw [top_zero e] at z;omega
    omega
  refine .inr ⟨r,v.row,v.src,v.left,?_⟩
  rw [erase_eq (c.trans (Fall.lower l).common) v.row
    (fun j hj => (v.low j hj).trans (l.lower_low (Nat.lt_of_lt_of_le hj h)).symm)]
  exact ord.erase v.row

theorem Fits.screen (e : Fits P Q i) (c : Common P Q) (l : Q.Live)
    (ord : Ordered Q.lower i) : Boundary P i := by
  rcases e with eq|⟨_,out⟩
  · subst P
    by_cases hi : i ≤ Q.root
    · exact .inl ⟨l,hi,ord⟩
    have h : 0 < Q.p Q.n Q.top := by rw [←l.root_eq];exact l.pos
    have lt : Q.p Q.n Q.top < i := by rw [←l.root_eq];omega
    exact (OutAt.mk l h lt h lt (fun _ _ => rfl)).screen c l ord
  exact out.screen c l ord


theorem Screen.of_good (pre : Pre X P) (st : X.Standard) (l : X.Live) :
    Screen P i X.n := by
  intro _
  rw [pre.take_eq]
  exact ⟨(st.take _).good.order.raise (Nat.zero_le _),
    Fits.screen (.inl rfl) (.refl _) l ((st.lower l).good.order.raise (Nat.zero_le _))⟩

theorem Stage.screen (w : Stage Z C G d) (pre : Pre (Z.quotient G d) Q)
    (fit : Fits (Z.quotient G d) (C.quotient G d) i) :
    Screen Q i (Z.quotient G d).n := by
  intro _
  rw [pre.take_eq]
  have z := w.base.qlive
  have ok := w.lower_ok
  have old : (Z.quotient G d).drop = (C.quotient G d).lower.drop := by
    rw [z.lower_drop,w.qfall.drop]
  rw [old]
  exact ⟨(ok.take _).good.order.raise (Nat.zero_le _),
     fit.screen w.qfall.common z (ok.good.order.raise (Nat.zero_le _))⟩

end BM.Table
