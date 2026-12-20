import RiseTail
/-! An environment for a recursive call. m bounds all terminal lengths.
Every ancestor already selected by the terminal tail is reachable up
to row m. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


def Head (P : Table h) (v a d : Nat) :=
  ∀ ⦃r⦄, 0 < r → P.p v r = if r ≤ d then a else 0

namespace Head

theorem low (e : Head P v a d) (hr : 0 < r) (hd : r ≤ d) : P.p v r = a := by
  rw [e hr,if_pos hd]

theorem high (e : Head P v a d) (hr : d < r) : P.p v r = 0 := by
  rw [e (by omega : 0 < r),if_neg (by omega : ¬r ≤ d)]

theorem ctrl (e : Head P v a d) (ha : 0 < a) : P.control v = d := by
  apply P.control_unique _ (fun _ hr => e.high hr)
  by_cases f : d = 0
  · exact .inl f
  exact .inr (by rw [e.low (by omega) (Nat.le_refl _)];omega)

theorem bound (e : Head P v a d) (ha : 0 < a) (hd : 0 < d) :
    v ≤ P.n ∧ d ≤ h ∧ a < v := by
  have l := e.low hd (Nat.le_refl _)
  simpa [l] using P.bound hd (show P.p v d ≠ 0 by omega)

theorem path (e : Head P v a d) (ha : 0 < a) (hd : 0 < d) (hr : r ≤ d) :
    Chain P r v a := by
  by_cases f : r = 0
  · subst r;exact .base _ (Nat.le_of_lt (e.bound ha hd).2.2)
  exact .step (by rw [e.low (by omega) hr];exact .refl _)

theorem regular (e : Head P v a d) (c : Chain P 1 (v-1) a) (r : Nat) :
    Chain P (r+1) (P.p v r) (P.p v (r+1)) := by
  by_cases f : d < r+1
  · rw [e.high f];exact .zero _ _ _
  rw [e.low (by omega : 0 < r+1) (by omega)]
  by_cases l : r = 0
  · subst r;rw [P.base];exact c
  rw [e.low (by omega : 0 < r) (by omega)];exact .refl _

end Head

structure Seed (P : Table h) (a m : Nat) (S : Spine) (T : Tail) : Prop where
  pos : 0 < a
  le : a ≤ P.n
  legal : S.Legal h
  small : S.mass + T.len ≤ m
  height : m ≤ S.depth
  lower : P.control a < S.depth
  track : Tail.Track P a m T

namespace Seed

theorem hm (w : Seed P a m S T) : 0 < m := by
  have := w.small;have := w.legal.mass_pos;omega

theorem fixed (w : Seed P a m S T) (le : a ≤ Q.n)
    (eq : ∀ ⦃i⦄, i ≤ a → ∀ r, Q.p i r = P.p i r) :
    Seed Q a m S T := by
  refine ⟨w.pos,le,w.legal,w.small,w.height,?_,w.track.change (fun _ _ hi _ => eq hi _)⟩
  rw [control_eq (eq (Nat.le_refl _))];exact w.lower

theorem ext (w : Seed P a m S T) (e : Pre P Q) : Seed Q a m S T :=
  w.fixed (Nat.le_trans w.le e.le) (fun _ hi r => (e.eq (Nat.le_trans hi w.le) r).symm)

theorem tall (w : Seed P a m (.more d b S) T) : d < S.depth := w.legal.2.1

theorem shift (w : Seed P a m (.more d b S) T) (e : Head P v a d) :
    Seed P v m S (T.push v b) := by
  have hd : 0 < d := w.legal.1
  have hb := e.bound w.pos hd
  have l := w.small
  rw [Spine.mass] at l
  have ht : m ≤ d := w.height
  have hu := w.tall
  refine ⟨by omega,hb.1,w.legal.2.2,by rw [Tail.len_push];omega,by omega,
    by rw [e.ctrl w.pos];exact hu,?_⟩
  exact (w.track.lift (fun _ hr => e.path w.pos hd (Nat.le_trans hr ht))).push (by omega) _

theorem stay (w : Seed P a m (.more d b S) T) : Seed P a m S (T.push a b) := by
  have l := w.small
  rw [Spine.mass] at l
  refine ⟨w.pos,w.le,w.legal.2.2,by rw [Tail.len_push];omega,
    Nat.le_trans w.height (Nat.le_of_lt w.tall),Nat.lt_trans w.lower w.tall,w.track.push w.pos _⟩

theorem left (w : Seed P a m (.more d b S) T) (syn : Tail.Sync a s p T) :
    Seed P a m S (.run a (leftCount s b)) := by
  have l := w.small
  rw [Spine.mass] at l
  refine ⟨w.pos,w.le,w.legal.2.2,?_,w.stay.height,w.stay.lower,.run _ w.pos _ _⟩
  rw [Tail.len_run,leftCount]
  have := syn.empty
  split <;> omega

end Seed
end BM.Table.Rise
