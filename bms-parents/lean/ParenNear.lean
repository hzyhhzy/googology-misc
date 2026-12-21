import ParenLop
/-!
Failure of the nearest-parent rule. A witness is an intermediate
position on the path of the preceding row whose parent misses
the target. In a standard prefix this test works in both directions.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


def Nearby (P : Table h) (x r : Nat) := Chain P r (P.p x (r-1)) (P.p x r)

instance : Decidable (Nearby P x r) :=
  inferInstanceAs (Decidable (Chain P r (P.p x (r-1)) (P.p x r)))

theorem Ordinary.nearby (o : P.Ordinary) (hx : x ≤ P.n) (hr : 0 < r) :
    Nearby P x r := by
  have t := o x hx (r-1)
  rw [Nat.sub_add_cancel hr] at t;exact t

theorem Marked.find_jump (mp : P.Marked) (hr : 0 < r) (hx : x ≤ P.n)
    (before : Chain P (r-1) x y) (past : Chain P (r-1) y u)
    (no : ¬Chain P r y u) :
    ∃ b, Chain P (r-1) y b ∧ u < b ∧ P.p b r < u := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have low := past.le
    have high := before.le
    have gt : u < y := by
      by_cases h : u = y
      · subst y;exact False.elim (no (.refl _))
      omega
    by_cases cut : P.p y r < u
    · exact ⟨y,.refl _,gt,cut⟩
    have path := mp.mono (by omega : y ≤ P.n) (Chain.one P r y) (by omega : r-1 ≤ r)
    obtain ⟨b,d,l,s⟩ := ih _ (P.lt (by omega) _) (before.trans path)
      (past.squeeze path (by omega)) (fun c => no (.step c))
    exact ⟨b,path.trans d,l,s⟩

def Bypass (P : Table h) (x r b : Nat) :=
  Chain P (r-1) (P.p x (r-1)) b ∧ P.p x r < b ∧ P.p b r < P.p x r

instance : Decidable (Bypass P x r b) := by unfold Bypass;infer_instance

theorem Focus.interval (w : Focus P x) (hi : i < x) (hr : 0 < r)
    (c : Chain P r i y) (d : Chain P (r-1) i z) (hz : y ≤ z) : Chain P r z y := by
  have m : i ≤ (P.take i).n := by rw [take_n];have := w.le;omega
  have rq : r-1+1=r := Nat.sub_add_cancel hr
  have cc : Chain (P.take i) (r-1+1) i y := by rw [rq];exact c.cut (P.take_pre _) m
  have q := (w.prior hi).interval m cc (d.cut (P.take_pre _) m) hz
  rw [rq] at q
  exact q.pre (P.take_pre _) (Nat.le_trans d.le m)

theorem Focus.near_iff (w : Focus P x) (hr : 0 < r) :
    ¬Nearby P x r ↔ ∃ b, Bypass P x r b := by
  constructor
  · intro ne
    have p := w.mp.parents w.le (Nat.sub_le r 1)
    exact w.mp.find_jump hr w.le (.one _ _ _) p ne
  rintro ⟨b,c,l,q⟩ n
  have t := w.interval (P.lt w.pos _) hr n c (Nat.le_of_lt l)
  have := (t.next (Nat.ne_of_gt l)).le
  omega

theorem Focus.ordinary_iff (w : Focus P x) : (P.take x).Ordinary ↔
    ∀ r, 0 < r → r ≤ h → Nearby P x r := by
  constructor
  · intro o r hr _
    have c := o.nearby (x := x) (by rw [w.len];omega) hr
    unfold Nearby at c
    rw [P.take_p (Nat.le_refl _),P.take_p (Nat.le_refl _)] at c
    exact c.pre (P.take_pre _) (by rw [w.len];exact P.le _ _)
  intro n i hi r
  rw [w.len] at hi
  rw [P.take_p hi,P.take_p hi]
  apply Chain.cut _ (P.take_pre _) (by rw [w.len];exact Nat.le_trans (P.le _ _) hi)
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    by_cases hh : r+1 ≤ h
    · exact n _ (Nat.succ_pos _) hh
    rw [P.above (by omega : h < r+1)];exact .zero _ _ _
  have u := (w.prior lt) i (by rw [take_n];have := w.le;omega) r
  rw [P.take_p (Nat.le_refl _),P.take_p (Nat.le_refl _)] at u
  exact u.pre (P.take_pre _) (by rw [take_n];have := w.le;have := P.le i r;omega)

theorem Focus.gap_iff (w : Focus P x) :
    P.gapStart x ≠ 0 ↔ ¬Nearby P x 1 := by
  rw [w.near_iff (by omega)]
  constructor
  · intro z
    have a := Crack.find w z
    have q := a.left
    have h := a.edge
    refine ⟨_,?_,by omega,a.skip⟩
    rw [P.base];exact .base _ (by omega)
  rintro ⟨i,c,l,f⟩
  have h := c.le
  rw [show 1-1=0 by omega,P.base] at h
  exact ((BM.first.spec (fun i => decide (P.p x 1 < i ∧ P.p i 1 < P.p x 1)) (x-1)).2.2
    i (by omega) h (decide_eq_true ⟨l,f⟩)).1

end BM.Table
