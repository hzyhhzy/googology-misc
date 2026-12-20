import BMStage
/-!
At a seam keep the anchor's first s parents and replace the higher
rows by the actual last column. This commutes with every lowering
whose control is strictly above s.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

def raiseAt (P : Table h) (a s : Nat) :=
  build h a (fun i r => if i = a ∧ s < r then P.p P.n r else P.p i r)

@[simp] theorem raise_n (P : Table h) (a s : Nat) : (P.raiseAt a s).n = a := rfl

theorem raise_fixed (P : Table h) (hi : i ≤ a) (e : i = a → r ≤ s) :
    (P.raiseAt a s).p i r = P.p i r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  unfold raiseAt
  have z : ¬(i = a ∧ s < r) := by omega
  rw [build_p hi (by omega) (by omega)]
  · rw [if_neg z]
  rw [if_neg z];exact P.lt (by omega) _

theorem raise_past (P : Table h) (hi : i < a) (s r : Nat) :
    (P.raiseAt a s).p i r = P.p i r := P.raise_fixed (Nat.le_of_lt hi) (by omega)

theorem raise_low (P : Table h) (a : Nat) (hr : r ≤ s) :
    (P.raiseAt a s).p a r = P.p a r := P.raise_fixed (Nat.le_refl _) (by omega)

structure CanRaise (P : Table h) (a s : Nat) : Prop where
  input : P.Ordinary
  pos : 0 < a
  lt : a < P.n
  row : 0 < s
  mid : P.p P.n s = P.p a s

namespace CanRaise

theorem small (w : CanRaise P a s) (hr : s ≤ r) : P.p P.n r < a := by
  have e := w.input.marked.row_le (Nat.le_refl _) hr
  rw [w.mid] at e
  exact Nat.lt_of_le_of_lt e (P.lt w.pos _)

theorem high (w : CanRaise P a s) (hr : s ≤ r) :
    (P.raiseAt a s).p a r = P.p P.n r := by
  rcases Nat.eq_or_lt_of_le hr with e|e
  · subst r
    rw [P.raise_low _ (Nat.le_refl _),w.mid]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  unfold raiseAt
  rw [build_p (Nat.le_refl _) (by omega) (by omega)]
  · simp [e]
  simp only [e,and_self,↓reduceIte]
  exact w.small hr

theorem ordinary (w : CanRaise P a s) : (P.raiseAt a s).Ordinary := by
  intro i hi r
  have ha := w.lt
  rw [raise_n] at hi
  by_cases e : i < a
  · rw [P.raise_past e,P.raise_past e]
    exact (w.input i (by omega) r).same (fun _ _ h =>
      P.raise_past (Nat.lt_of_le_of_lt (Nat.le_trans h (P.le _ _)) e) _ _)
  rw [show i = a by omega]
  by_cases hr : r < s
  · rw [P.raise_low _ (Nat.le_of_lt hr),P.raise_low _ hr]
    exact (w.input a (by omega) r).same (fun _ _ h =>
      P.raise_past (Nat.lt_of_le_of_lt h (P.lt w.pos _)) _ _)
  rw [w.high (by omega : s ≤ r),w.high (by omega : s ≤ r+1)]
  exact (w.input _ (Nat.le_refl _) r).same (fun _ _ h =>
    P.raise_past (Nat.lt_of_le_of_lt h (w.small (by omega))) _ _)

theorem top (w : CanRaise P a s) (ht : s < P.top) : (P.raiseAt a s).top = P.top := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  apply control_unique
  · right
    rw [raise_n,w.high (Nat.le_of_lt ht),←l.root_eq]
    exact Nat.ne_of_gt l.pos
  intro r hr
  rw [raise_n,w.high (by omega : s ≤ r),top_zero hr]

theorem root (w : CanRaise P a s) (ht : s < P.top) : (P.raiseAt a s).root = P.root := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  have q : (P.raiseAt a s).Live := by unfold Live;rw [w.top ht];exact l
  rw [q.root_eq,raise_n,w.top ht,w.high (Nat.le_of_lt ht),l.root_eq]

theorem lower (w : CanRaise P a s) (ht : s < P.top) : CanRaise P.lower a s := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  exact ⟨w.input.lower,w.pos,by rw [l.lower_n];exact w.lt,w.row,
    by rw [l.lower_low ht,lower_old w.lt,w.mid]⟩

theorem commute (w : CanRaise P a s) (ht : s < P.top) :
    (P.raiseAt a s).lower = P.lower.raiseAt a s := by
  have l : P.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  have q : (P.raiseAt a s).Live := by unfold Live;rw [w.top ht];exact l
  apply Table.ext (by rw [q.lower_n,raise_n,raise_n])
  intro i _ hi r hr _
  rw [q.lower_n,raise_n] at hi
  by_cases e : i < a
  · rw [lower_old (by rw [raise_n];exact e : i < (P.raiseAt a s).n),raise_past _ e,
      raise_past _ e,lower_old (Nat.lt_trans e w.lt)]
  rw [show i = a by omega]
  have h1 : (P.raiseAt a s).lower.p a r = (P.raiseAt a s).seam r := q.lower_last _
  rw [h1,seam,w.top ht,raise_n,w.root ht]
  by_cases e1 : s < r
  · rw [(w.lower ht).high (Nat.le_of_lt e1),l.lower_n,l.lower_last,seam,w.high (Nat.le_of_lt e1)]
    rw [raise_past _ (by rw [l.root_eq];exact w.small (Nat.le_of_lt ht) : P.root < a)]
  rw [if_pos (by omega : r < P.top),P.raise_low _ (by omega),P.lower.raise_low _ (by omega),
    lower_old w.lt]

end CanRaise

end BM.Table
