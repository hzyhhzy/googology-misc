import BMSibling
/-!
A single fresh column with rows 1 through s pointing to a. It is used
as a finite witness, including on prefixes of unrolled tables.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def write (P : Table h) (f : Nat → Nat) :=
  build h (P.n+1) fun i r => if i ≤ P.n then P.p i r else f r

@[simp] theorem write_n (P : Table h) (f : Nat → Nat) : (P.write f).n = P.n+1 := rfl

theorem write_pre (P : Table h) (f : Nat → Nat) : Pre P (P.write f) := by
  refine ⟨by rw [write_n];omega,?_⟩
  intro i hi r
  by_cases h0 : i = 0
  · simp [h0]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hh : h < r
  · rw [P.above hh,(P.write f).above hh]
  unfold write
  rw [build_p (by omega) (by omega) (by omega)] <;> simp only [if_pos hi]
  exact P.lt (by omega) _

theorem write_last {f : Nat → Nat} (hr : 0 < r) (hh : r ≤ h) (hf : f r ≤ P.n) :
    (P.write f).p (P.n+1) r = f r := by
  unfold write
  rw [build_p (Nat.le_refl _) hr hh] <;>
    simp only [if_neg (by omega : ¬P.n+1 ≤ P.n)]
  omega

def pulse (P : Table h) (a s : Nat) := P.write fun r => if r ≤ s then a else 0

theorem pulse_pre (P : Table h) (a s : Nat) : Pre P (P.pulse a s) := P.write_pre _

@[simp] theorem pulse_n (P : Table h) (a s : Nat) : (P.pulse a s).n = P.n+1 := rfl

theorem pulse_last (ha : a ≤ P.n) (hs : s ≤ h) (hr : 0 < r) :
    (P.pulse a s).p (P.n+1) r = if r ≤ s then a else 0 := by
  by_cases hh : h < r
  · rw [(P.pulse a s).above hh,if_neg (by omega : ¬r ≤ s)]
  exact write_last hr (by omega) (by split <;> omega)

theorem pulse_top (ha0 : 0 < a) (ha : a ≤ P.n) (hs : s ≤ h) :
    (P.pulse a s).top = s := by
  apply control_unique
  · by_cases e : s = 0
    · exact .inl e
    exact .inr (by rw [pulse_n,pulse_last ha hs (by omega : 0 < s),if_pos (Nat.le_refl _)];omega)
  intro r hr
  rw [pulse_n,pulse_last ha hs (by omega : 0 < r),if_neg (by omega : ¬r ≤ s)]

theorem pulse_live (ha0 : 0 < a) (ha : a ≤ P.n) (hs0 : 0 < s) (hs : s ≤ h) :
    (P.pulse a s).Live := by unfold Live; rw [pulse_top ha0 ha hs];exact hs0

theorem pulse_root (ha0 : 0 < a) (ha : a ≤ P.n) (hs0 : 0 < s) (hs : s ≤ h) :
    (P.pulse a s).root = a := by
  rw [(pulse_live ha0 ha hs0 hs).root_eq,pulse_top ha0 ha hs,pulse_n,
    pulse_last ha hs hs0,if_pos (Nat.le_refl _)]

theorem Marked.extend (hm : P.Marked) (pre : Pre P Q) (hn : Q.n = P.n+1)
    (ok : ∀ r, 0 < r → Q.p Q.n (r+1) ≠ 0 → Chain Q r (Q.p Q.n r) (Q.p Q.n (r+1))) :
    Q.Marked := by
  intro i hi r
  by_cases he : i ≤ P.n
  · rw [←pre.eq he,←pre.eq he]
    exact (hm _ he _).pre pre (Nat.le_trans (P.le _ _) he)
  rw [show i = Q.n by omega]
  by_cases hz : Q.p Q.n (r+1) = 0
  · rw [hz];exact .zero _ _ _
  by_cases hr : r = 0
  · subst r
    apply Chain.base
    rw [base]
    exact Nat.le_sub_one_of_lt (Q.lt (by omega) _)
  exact ok _ (by omega) hz

theorem Marked.pulse (hm : P.Marked) (ha : a ≤ P.n) (hs : s ≤ h) :
    (P.pulse a s).Marked := by
  apply hm.extend (P.pulse_pre a s) rfl
  intro r hr hne
  rw [pulse_n,pulse_last ha hs (by omega : 0 < r+1)] at hne
  have hj : r+1 ≤ s := by split at hne <;> omega
  rw [pulse_n,pulse_last ha hs hr,pulse_last ha hs (by omega : 0 < r+1),
    if_pos hj,if_pos (by omega : r ≤ s)]
  exact .refl _

theorem Pre.pulse_emb (e : Pre P Q) (ha : a ≤ P.n) (hs : s ≤ h)
    (hx : P.n < x) (hx' : x ≤ Q.n) (w : ∀ r, 0 < r → r ≤ s → Chain Q r x a) :
    Emb (P.pulse a s) Q (fun i => if i ≤ P.n then i else x) := by
  refine Emb.of_pos (by simp) (by rw [pulse_n,if_neg (by omega : ¬P.n+1 ≤ P.n)]; exact hx')
    (fun {i j} hij hj => by rw [pulse_n] at hj;split <;> split <;> omega) ?_
  intro i _ hi r hr ne
  rw [pulse_n] at hi
  by_cases he : i ≤ P.n
  · rw [if_pos he,←(P.pulse_pre a s).eq he,if_pos (Nat.le_trans (P.le _ _) he),e.eq he]
    exact .one _ _ _
  rw [show i=P.n+1 by omega,pulse_last ha hs hr] at ne ⊢
  have hj : r ≤ s := by split at ne <;> omega
  rw [if_neg (by omega : ¬P.n+1 ≤ P.n),if_pos hj,if_pos ha]
  exact w _ hr hj

def cap (P : Table h) (a s : Nat) := (P.take a).pulse a s

theorem cap_n (ha : a ≤ P.n) (s : Nat) : (P.cap a s).n = a+1 := by
  rw [cap,pulse_n,take_n,Nat.min_eq_left ha]

theorem cap_pre (_ha : a ≤ P.n) (s : Nat) : Pre (P.take a) (P.cap a s) :=
  (P.take a).pulse_pre _ _

theorem cap_old (hi : i ≤ a) (ha : a ≤ P.n) (s r : Nat) : (P.cap a s).p i r = P.p i r := by
  rw [←(cap_pre ha s).eq (by rw [take_n];omega : i ≤ (P.take a).n),P.take_p hi]

theorem cap_last (ha : a ≤ P.n) (hs : s ≤ h) (hr : 0 < r) :
    (P.cap a s).p (a+1) r = if r ≤ s then a else 0 := by
  have e : (P.take a).n = a := Nat.min_eq_left ha
  have z := pulse_last (Nat.le_of_eq e.symm) hs hr
  rw [e] at z
  exact z

end BM.Table
