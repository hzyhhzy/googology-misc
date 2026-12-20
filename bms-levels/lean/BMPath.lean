import BMOrder
/-!
Chain is the reflexive parent path, including 0. Ordinary chooses a
parent on the same-row path from the previous-row parent. Marked only
requires membership on the previous-row path from the column itself.
-/
namespace BM.Table
set_option autoImplicit false

variable {h i j k x y z t r s : Nat} {P Q : Table h}

inductive Chain (P : Table h) (r : Nat) : Nat → Nat → Prop
| refl (i : Nat) : Chain P r i i
| step {i j : Nat} : Chain P r (P.p i r) j → Chain P r i j

namespace Chain

theorem one (P : Table h) (r i : Nat) : Chain P r i (P.p i r) := .step (.refl _)

theorem le (c : Chain P r x y) : y ≤ x := by
  induction c with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (P.le _ _)

theorem trans (c : Chain P r x y) (d : Chain P r y z) : Chain P r x z := by
  induction c with
  | refl => exact d
  | step _ ih => exact .step (ih d)

theorem next (c : Chain P r x y) (ne : x ≠ y) : Chain P r (P.p x r) y := by
  cases c with
  | refl => contradiction
  | step d => exact d

theorem squeeze (c : Chain P r x y) (d : Chain P r x z) (hle : y ≤ z) :
    Chain P r z y := by
  induction d with
  | refl => exact c
  | @step i j d ih =>
    by_cases e : i = y
    · have := d.le
      have := P.le i r
      rw [show j = y by omega]
      exact .refl _
    exact ih (c.next e) hle

theorem zero (P : Table h) (r x : Nat) : Chain P r x 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; exact .refl _
    exact .step (ih _ (P.lt (by omega) _))

theorem base (P : Table h) (hl : y ≤ x) : Chain P 0 x y := by
  induction x with
  | zero => rw [show y = 0 by omega]; exact .refl _
  | succ x ih =>
    by_cases he : y = x+1
    · subst y; exact .refl _
    apply step
    rw [P.base]
    exact ih (by omega)

/-- Transport an ancestor path along a map known on the relevant interval. -/
theorem map (c : Chain P r x y) (f : Nat → Nat)
    (s : ∀ i, y < i → i ≤ x → Chain Q r (f i) (f (P.p i r))) :
    Chain Q r (f x) (f y) := by
  induction c with
  | refl => exact .refl _
  | @step i j c ih =>
    by_cases e : j = i
    · subst j; exact .refl _
    have := c.le
    have hp := P.le i r
    exact (s i (by omega) (Nat.le_refl _)).trans
      (ih fun t ht hu => s t ht (Nat.le_trans hu hp))

theorem same (c : Chain P r x y) (hq : ∀ i, y < i → i ≤ x → Q.p i r = P.p i r) :
    Chain Q r x y := by
  apply c.map id
  intro i hi hi'
  change Chain Q r i (P.p i r)
  rw [← hq i hi hi']
  exact .one _ _ _

theorem pre (c : Chain P r x y) (hp : Pre P Q) (hx : x ≤ P.n) : Chain Q r x y :=
  c.same fun _ _ hi => (hp.eq (Nat.le_trans hi hx) _).symm

theorem cut (c : Chain P r x y) (hp : Pre Q P) (hx : x ≤ Q.n) : Chain Q r x y :=
  c.same fun _ _ hi => hp.eq (Nat.le_trans hi hx) _

theorem crossed (c : Chain P r x y) (hy : y < t) (hx : t ≤ x) :
    ∃ z, Chain P r x z ∧ t ≤ z ∧ P.p z r < t ∧ Chain P r (P.p z r) y := by
  induction c with
  | refl => omega
  | @step i j c ih =>
    by_cases e : t ≤ P.p i r
    · obtain ⟨z,hz,a,b,d⟩ := ih hy e
      exact ⟨z,.step hz,a,b,d⟩
    exact ⟨i,.refl _,hx,by omega,c⟩
end Chain

def Marked (P : Table h) : Prop :=
  ∀ i, i ≤ P.n → ∀ r, Chain P r (P.p i r) (P.p i (r+1))

def Ordinary (P : Table h) : Prop :=
  ∀ i, i ≤ P.n → ∀ r, Chain P (r+1) (P.p i r) (P.p i (r+1))

theorem Ordinary.of_ne
    (hp : ∀ i r, P.p i (r+1) ≠ 0 → Chain P (r+1) (P.p i r) (P.p i (r+1))) :
    P.Ordinary := by
  intro i _ r
  by_cases h0 : P.p i (r+1) = 0
  · rw [h0]; exact .zero _ _ _
  exact hp _ _ h0

theorem Marked.of_ne
    (hp : ∀ i r, P.p i (r+1) ≠ 0 → Chain P r (P.p i r) (P.p i (r+1))) :
    P.Marked := by
  intro i _ r
  by_cases h0 : P.p i (r+1) = 0
  · rw [h0]; exact .zero _ _ _
  exact hp _ _ h0

theorem Ordinary.marked (ho : P.Ordinary) : P.Marked := by
  intro i hi r
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i = 0
    · simp only [e,zero]; exact .refl _
    let a := P.p i r
    have ha : a < i := P.lt (by omega) _
    have aux : ∀ {x y}, Chain P (r+1) x y → x < i → Chain P r x y := by
      intro x y c
      induction c with
      | refl => exact fun _ => .refl _
      | @step x y c sub =>
        intro hx
        exact .step ((ih x hx (by omega)).trans
          (sub (Nat.lt_of_le_of_lt (P.le _ _) hx)))
    exact aux (ho i hi r) ha

theorem Marked.lower (hm : P.Marked) (hx : x ≤ P.n) (c : Chain P (r+1) x y) :
    Chain P r x y := by
  induction c with
  | refl => exact .refl _
  | @step x y c ih =>
    exact .step ((hm x hx r).trans (ih (Nat.le_trans (P.le _ _) hx)))

theorem Marked.mono (hm : P.Marked) (hx : x ≤ P.n) (c : Chain P r x y) (hs : s ≤ r) :
    Chain P s x y := by
  induction r with
  | zero => rw [show s = 0 by omega]; exact c
  | succ r ih =>
    by_cases e : s = r+1
    · rw [e]; exact c
    exact ih (hm.lower hx c) (by omega)

theorem Marked.parents (hm : P.Marked) (hx : x ≤ P.n) (hs : s ≤ r) :
    Chain P s (P.p x s) (P.p x r) := by
  by_cases hz : x = 0
  · rw [hz, P.zero, P.zero]; exact .refl _
  exact (hm.mono hx (.one _ _ _) hs).next (Nat.ne_of_gt (P.lt (by omega) _))

theorem Marked.row_le (hm : P.Marked) (hx : x ≤ P.n) (hs : s ≤ r) :
    P.p x r ≤ P.p x s := (hm.parents hx hs).le

theorem Marked.first (hm : P.Marked) (hx : x ≤ P.n) (hp : 0 < r) :
    Chain P 1 x (P.p x r) := hm.mono hx (.one _ _ _) hp

theorem Marked.pre (hm : P.Marked) (hp : Pre Q P) : Q.Marked := by
  intro i hi r
  rw [hp.eq hi, hp.eq hi]
  exact (hm i (Nat.le_trans hi hp.le) r).cut hp (Nat.le_trans (P.le _ _) hi)

theorem Ordinary.pre (hm : P.Ordinary) (hp : Pre Q P) : Q.Ordinary := by
  intro i hi r
  rw [hp.eq hi, hp.eq hi]
  exact (hm i (Nat.le_trans hi hp.le) r).cut hp (Nat.le_trans (P.le _ _) hi)

theorem Marked.take (hm : P.Marked) (n : Nat) : (P.take n).Marked := hm.pre (P.take_pre _)
theorem Ordinary.take (ho : P.Ordinary) (n : Nat) : (P.take n).Ordinary := ho.pre (P.take_pre _)

/-- In an ordinary table a walk on row r+1 cannot skip any of its
ancestors during the underlying row-r walk. -/
theorem Ordinary.interval (ho : P.Ordinary) (hx : x ≤ P.n)
    (c : Chain P (r+1) x y) (d : Chain P r x z) (hz : y ≤ z) : Chain P (r+1) z y := by
  induction d with
  | refl => exact c
  | @step i j d ih =>
    by_cases he : y = i
    · have := d.le
      have := P.le i r
      rw [show j = y by omega]; exact .refl _
    exact ih (Nat.le_trans (P.le _ _) hx)
      ((ho i hx r).trans (c.next (Ne.symm he))) hz

theorem Ordinary.forest (ho : P.Ordinary) (hx : x ≤ P.n)
    (c : Chain P 1 x y) (hy : y ≤ z) (hz : z ≤ x) : Chain P 1 z y :=
  ho.interval hx c (.base _ hz) hy

theorem Ordinary.inside (ho : P.Ordinary) (hx : x ≤ P.n)
    (c : Chain P 1 x y) (hy : y < z) (hz : z ≤ x) : y ≤ P.p z 1 :=
  ((ho.forest hx c (Nat.le_of_lt hy) hz).next (Nat.ne_of_gt hy)).le

theorem diag_ordinary (h n : Nat) : (diag h n).Ordinary := by
  apply Ordinary.of_ne
  intro i r hp
  have hs := (diag h n).bound (Nat.succ_pos r) hp
  rw [diag_n] at hs
  rw [diag_p hs.1 (show r ≤ h by omega), diag_p hs.1 hs.2.1]
  exact .refl _

end BM.Table
