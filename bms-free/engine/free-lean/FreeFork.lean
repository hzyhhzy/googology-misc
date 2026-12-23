import FreeSafeTurn
/-!
A bound on simultaneous ancestry in rows 1 and 2, including after
arbitrarily many steps. This is a combinatorial bound, not a rank bound.
-/
namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j x y z k : Nat} {d : Nat → Nat}

/-- A positive third parent is the base. Other positions are their own bases. -/
def home (P : Table 3) (i : Nat) := if P.p i 3 = 0 then i else P.p i 3

@[simp] theorem home_zero (P : Table 3) : home P 0 = 0 := by simp [home]

theorem home_le (P : Table 3) (i : Nat) : home P i ≤ i := by
  unfold home
  split
  · exact Nat.le_refl _
  exact P.le _ _

theorem lo_le (P : Table 3) (i : Nat) : P.p i 3 ≤ home P i := by
  unfold home
  split
  · exact P.le _ _
  exact Nat.le_refl _

theorem at_home (h : 0 < P.p i 3) : home P i = P.p i 3 :=
  if_neg (Nat.ne_of_gt h)

theorem below_home (h : home P i < i) : 0 < P.p i 3 := by
  by_cases hi : P.p i 3 = 0
  · simp [home,hi] at h
  omega

structure At (P : Table 3) (d : Nat → Nat) (k i : Nat) : Prop where
  cap : d i ≤ k
  third : home P (P.p i 3) = P.p i 3
  group : 0 < P.p i 3 → 0 < P.p i 2 → home P (P.p i 2) = P.p i 3
  low : 0 < P.p i 1 → home P (P.p i 1) < P.p i 1
  past : 0 < P.p i 1 → P.p i 3 ≤ home P (P.p i 1)
  order : 0 < P.p i 1 → home P (P.p i 2) ≤ home P (P.p i 1)
  depth : home P (P.p i 2) < P.p i 2 → d (P.p i 2) < d i

def Cert (P : Table 3) (d : Nat → Nat) (k : Nat) : Prop :=
  ∀ ⦃i⦄, i ≤ P.n → At P d k i

theorem At.mid (a : At P d k i) : home P (P.p i 2) ≤ home P i := by
  by_cases h : P.p i 3 = 0
  · rw [show home P i = i from if_pos h]
    exact Nat.le_trans (home_le _ _) (P.le _ _)
  rw [at_home (Nat.pos_of_ne_zero h)]
  by_cases g : P.p i 2 = 0
  · rw [g,home_zero]; exact Nat.zero_le _
  exact Nat.le_of_eq (a.group (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero g))

theorem Cert.first (c : Cert P d k) (p : Chain P 1 x y) (hx : x ≤ P.n)
    (hy : 0 < y) (a : home P x < x) : home P y < y ∧ home P x ≤ home P y := by
  induction p with
  | refl => exact ⟨a,Nat.le_refl _⟩
  | @step i j p ih =>
    have pos := Nat.lt_of_lt_of_le hy p.le
    have z := c hx
    obtain ⟨u,v⟩ := ih (Nat.le_trans (P.le _ _) hx) hy (z.low pos)
    rw [at_home (below_home a)]
    exact ⟨u,Nat.le_trans (z.past pos) v⟩

theorem Cert.second (c : Cert P d k) (p : Chain P 2 x y) (hx : x ≤ P.n) :
    home P y ≤ home P x := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (ih (Nat.le_trans (P.le _ _) hx)) (c hx).mid

theorem Cert.same (c : Cert P d k) (p : Chain P 2 x y) (hx : x ≤ P.n)
    (a : home P y < y) (b : home P x ≤ home P y) : d y ≤ d x := by
  induction p with
  | refl => exact Nat.le_refl _
  | @step i j p ih =>
    have v := Nat.le_trans (c hx).mid b
    have lt := Nat.lt_of_le_of_lt v (Nat.lt_of_lt_of_le a p.le)
    exact Nat.le_trans (ih (Nat.le_trans (P.le _ _) hx) a v)
      (Nat.le_of_lt ((c hx).depth lt))

theorem Cert.common (c : Cert P d k) (hx : x ≤ P.n) (hy : 0 < y) (lt : y < x)
    (p : Chain P 1 x y) (q : Chain P 2 x y) : d y < d x := by
  have a := p.next (Nat.ne_of_gt lt)
  have b := q.next (Nat.ne_of_gt lt)
  have pos := Nat.lt_of_lt_of_le hy a.le
  obtain ⟨u,v⟩ := c.first a (Nat.le_trans (P.le _ _) hx) hy ((c hx).low pos)
  have w := Nat.le_trans ((c hx).order pos) v
  have e := Nat.lt_of_le_of_lt w (Nat.lt_of_lt_of_le u b.le)
  exact Nat.lt_of_le_of_lt (c.same b (Nat.le_trans (P.le _ _) hx) u w) ((c hx).depth e)

theorem Cert.bound (c : Cert P d k) {e : Nat → Nat}
    (sz : e x ≤ P.n) (pos : 0 < e 0)
    (lt : ∀ i, i < x → e i < e (i+1))
    (p : ∀ i, i < x → Chain P 1 (e (i+1)) (e i))
    (q : ∀ i, i < x → Chain P 2 (e (i+1)) (e i)) : x ≤ k := by
  suffices 0 < e x ∧ x ≤ d (e x) from Nat.le_trans this.2 (c sz).cap
  induction x with
  | zero => exact ⟨pos,Nat.zero_le _⟩
  | succ i ih =>
    have a := lt i (by omega)
    obtain ⟨b,h⟩ := ih (by omega) (fun t r => lt t (by omega))
      (fun t r => p t (by omega)) (fun t r => q t (by omega))
    have := c.common sz b a (p i (by omega)) (q i (by omega))
    omega

end BM.Table.Free.Fork
