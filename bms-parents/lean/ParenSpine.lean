import ParenCrown
/-!
A sequence of row-r ancestors gives genuine same-width
lowerings. At a standard anchor the inherited suffix cannot fall
below the old one while the old r-parent is strictly earlier.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Crown.lower_cap (w : Crown P i r u) (eq : P.p u r = t) (ht : 0 < t)
    [R : Rank h] : Fall (P.inheritAt i r u) (P.capAt i r t) := by
  have sub := w.mp.mono (Nat.le_trans (Nat.le_of_lt w.lt) w.le) (Chain.one P r u) (Nat.sub_le r 1)
  rw [eq] at sub
  have v := w.low sub ht
  have same : (P.inheritAt i r u).erase (r+1) = P.capAt i r t := by
    apply Table.ext (A := (P.inheritAt i r u).erase (r+1)) (B := P.capAt i r t)
      (w.size.trans v.n.symm)
    intro j _ hi s _ _
    rw [erase_n,w.size] at hi
    rcases Nat.eq_or_lt_of_le hi with e|lt
    · subst j
      by_cases ge : r < s
      · have h := (P.inheritAt i r u).erase_above (Nat.succ_pos r) ge
        rw [w.size] at h;rw [h,v.above ge]
      rw [erase_below _ (by rw [w.size];omega) (.inr (by omega : s < r+1))]
      rcases Nat.eq_or_lt_of_le (by omega : s ≤ r) with e|lt
      · rw [e,w.high (Nat.le_refl _),eq,v.hit]
      rw [w.under lt,v.beforeRow lt]
    rw [erase_below _ (by rw [w.size];omega) (.inl (by rw [w.size];omega)),w.old lt,v.prior lt]
  have e := fall_erase (P.inheritAt i r u) (Nat.succ_pos r)
  rw [same] at e
  exact e

theorem Crown.lower_to (w : Crown P i r u) (eq : P.p u r = t) (ht : 0 < t)
    [R : Rank h] : Fall (P.inheritAt i r u) (P.inheritAt i r t) := by
  have sub := w.mp.mono (Nat.le_trans (Nat.le_of_lt w.lt) w.le) (Chain.one P r u) (Nat.sub_le r 1)
  rw [eq] at sub
  have v := w.low sub ht
  exact (w.lower_cap eq ht).trans (Fall.lower v.live)

theorem Crown.cap_fall [R : Rank h] (w : Crown P i r u) (path : Chain P r u t) (ht : 0<t) :
    Fall (P.capAt i r u) (P.capAt i r t) := by
  induction path with
  | refl => exact .refl _
  | @step j t d ih =>
    have hj := Nat.lt_of_lt_of_le ht d.le
    have c := w.mp.mono (Nat.le_trans (Nat.le_of_lt w.lt) w.le) (.one P r j) (Nat.sub_le r 1)
    exact (Fall.lower w.live).trans ((w.lower_cap rfl hj).trans (ih (w.low c hj) ht))

theorem Crown.fall [R : Rank h] (w : Crown P i r u) (path : Chain P r u t) (ht : 0 < t) :
    Fall (P.inheritAt i r u) (P.inheritAt i r t) := by
  induction path with
  | refl => exact .refl _
  | @step j t d ih =>
    have hj := Nat.lt_of_lt_of_le ht d.le
    have c := w.mp.mono (Nat.le_trans (Nat.le_of_lt w.lt) w.le) (.one P r j) (Nat.sub_le r 1)
    exact (w.lower_to rfl hj).trans (ih (w.low c hj) ht)

theorem Crown.bridge (w : Crown P i r u) (o : (P.take i).Ordinary) (low : P.p i r < u) :
    Chain P r (P.p u r) (P.p i r) := by
  have hi := w.lt
  have hr := w.row
  have g := w.path.cut (P.take_pre i) (Nat.le_of_eq w.nt.symm)
  have f : Chain (P.take i) (r-1+1) i (P.p i r) := by
    rw [Nat.sub_add_cancel hr,←P.take_p (Nat.le_refl i)]
    exact .one _ _ _
  have h := o.interval (Nat.le_of_eq w.nt.symm) f g (Nat.le_of_lt low)
  rw [Nat.sub_add_cancel hr] at h
  exact (h.pre (P.take_pre _) (by rw [w.nt];omega)).next (Nat.ne_of_gt low)

theorem Crown.notLower (w : Crown P i r u) (st : (P.take i).Standard) (low : P.p i r < u) :
    ¬ P.inheritAt i r u ≺ₗ P.take i := by
  intro d
  obtain ⟨j,s,e⟩ : ∃ j s, Diff (P.inheritAt i r u) (P.take i) j s :=
    ⟨_,_,d.difference (by rw [w.nt,w.size];omega)⟩
  have h := e.lt
  have ji : j = i := by
    have := e.left
    rw [w.size] at this
    by_cases f : j < i
    · rw [w.old f,P.take_p (Nat.le_of_lt f)] at h;omega
    omega
  subst j
  rw [P.take_p (Nat.le_refl _)] at h
  have le := (w.bridge st.ordinary low).le
  rcases Nat.lt_trichotomy s r with l|l|l
  · rw [w.under l] at h;omega
  · rw [l,w.high (Nat.le_refl _)] at h;omega
  have pos := w.row
  have lt := w.lt
  have pair : Pair (P.take i) (r-1) u i := by
    refine ⟨by have := w.hh;omega,w.pos,lt,Nat.le_of_eq w.nt.symm,
      w.path.cut (P.take_pre _) (Nat.le_of_eq w.nt.symm),?_⟩
    rw [Nat.sub_add_cancel pos,P.take_p (Nat.le_of_lt lt),←e.rows _ l,w.high (Nat.le_refl _)]
  have z := (st.good.order (Nat.zero_le _) pair).lead s (by omega) (by
    intro j hj js
    rw [←e.rows _ js,w.high (by omega : r ≤ j),P.take_p (Nat.le_of_lt lt)])
  rw [P.take_p (Nat.le_refl _),P.take_p (Nat.le_of_lt lt)] at z
  rw [w.high (by omega : r ≤ s)] at h
  omega

theorem Crown.equal_or_up (w : Crown P i r u) (st : (P.take i).Standard) (low : P.p i r < u) :
    P.inheritAt i r u = P.take i ∨ P.take i ≺ₗ P.inheritAt i r u :=
  (lex_total _ _).resolve_left (w.notLower st low)

end BM.Table
