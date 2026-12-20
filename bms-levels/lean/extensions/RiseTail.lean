import RisePlan
/-! Tail compatibility, and the invariant making the branching mask
independent of which path the column query follows. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


namespace Tail

structure Track (P : Table h) (a m : Nat) (T : Tail) : Prop where
  pos : ∀ {i}, 0 < i → i ≤ T.len → 0 < T.get i
  reach : ∀ {i r}, 0 < i → i ≤ T.len → r ≤ m → Chain P r a (T.get i)
  order : ∀ {i j r}, 0 < i → i ≤ j → j ≤ T.len → r ≤ m → Chain P r (T.get i) (T.get j)

namespace Track

theorem le (w : Track P a m T) (i : Nat) : T.get i ≤ a := by
  by_cases e : i = 0 ∨ T.len < i
  · rw [T.zero e];omega
  exact (w.reach (by omega : 0 < i) (by omega) (Nat.zero_le _)).le

theorem mono (w : Track P a m T) (e : i ≤ j) (hi : 0 < i) : T.get j ≤ T.get i := by
  by_cases h : T.len < j
  · rw [T.zero (.inr h)];omega
  exact (w.order hi e (by omega) (Nat.zero_le _)).le

theorem nz (w : Track P a m T) (hi : 0 < i) : 0 < T.get i ↔ i ≤ T.len := by
  refine ⟨fun e => ?_,w.pos hi⟩
  exact Nat.le_of_not_gt fun d => Nat.ne_of_gt e (T.zero (.inr d))

theorem change (w : Track P a m T)
    (same : ∀ ⦃x r⦄, x ≤ a → r ≤ m → Q.p x r = P.p x r) :
    Track Q a m T := by
  refine ⟨w.pos,?_,?_⟩
  · intro i r hi hj hr
    exact (w.reach hi hj hr).same (fun _ _ e => same e hr)
  intro i j r hi hij hj hr
  exact (w.order hi hij hj hr).same (fun _ _ e => same (Nat.le_trans e (w.le _)) hr)

theorem ext (w : Track P a m T) (e : Pre P Q) (ha : a ≤ P.n) : Track Q a m T :=
  w.change (fun _ _ h _ => (e.eq (Nat.le_trans h ha) _).symm)

theorem lift (w : Track P a m T) (e : ∀ r, r ≤ m → Chain P r b a) :
    Track P b m T :=
  ⟨w.pos,fun h k l => (e _ l).trans (w.reach h k l),w.order⟩

theorem push (w : Track P a m T) (ha : 0 < a) (b : Nat) :
    Track P a m (T.push a b) := by
  constructor
  · intro i hi hi'
    rw [len_push] at hi'
    by_cases e : i ≤ b
    · rw [T.front hi e];exact ha
    rw [T.back (by omega : b < i)]
    exact w.pos (by omega) (by omega)
  · intro i r hi hi' hr
    rw [len_push] at hi'
    by_cases e : i ≤ b
    · rw [T.front hi e];exact .refl _
    rw [T.back (by omega : b < i)]
    exact w.reach (by omega) (by omega) hr
  intro i j r hi hj hj' hr
  rw [len_push] at hj'
  by_cases e : j ≤ b
  · rw [T.front hi (by omega : i ≤ b),T.front (by omega : 0 < j) e]
    exact .refl _
  rw [T.back (by omega : b < j)]
  by_cases e : i ≤ b
  · rw [T.front hi e]
    exact w.reach (by omega) (by omega) hr
  rw [T.back (by omega : b < i)]
  exact w.order (by omega) (by omega) (by omega) hr

theorem run (P : Table h) (ha : 0 < a) (m b : Nat) : Track P a m (.run a b) := by
  have e : Track P a m empty := by
    constructor <;> simp [empty] <;> intros <;> omega
  exact e.push ha b

end Track

structure Sync (a s p : Nat) (T : Tail) : Prop where
  empty : s = 0 ↔ T.len = 0
  once : s = 1 → T.len = 1 ∧ T.get 1 = a
  many : 2 ≤ s → (0 < p ↔ 2 ≤ T.len ∧ T.get 1 = a)

namespace Sync

theorem init (a b : Nat) : Sync a b b (.run a b) := by
  constructor
  · simp
  · simp [run_get _ _ Nat.one_pos];omega
  intro hb
  simp [run_get _ _ Nat.one_pos];omega

theorem yes (w : Sync a s p T) (e : branch s p b) :
    (s = 0 ∧ T.len = 0 ∧ 0 < b) ∨ (0 < s ∧ 2 ≤ T.len ∧ T.get 1 = a) := by
  rcases e with ⟨e,h⟩|⟨e,h⟩
  · exact .inl ⟨e,w.empty.mp e,h⟩
  exact .inr ⟨by omega,(w.many e).mp h⟩

theorem no (w : Sync a s p T) (e : ¬branch s p b) :
    (T.len = 0 → b = 0) ∧ (T.get 1 = a → T.len ≤ 1) := by
  unfold branch at e
  have := w.empty
  have := w.once
  have := w.many
  refine ⟨by omega,fun q => ?_⟩
  by_cases hs : 2 ≤ s
  · have := w.many hs;omega
  by_cases hs : s = 1
  · have := w.once hs;omega
  omega

theorem left (w : Sync a s p T) (e : branch s p b) :
    Sync a (s+b) b (.run a (leftCount s b)) := by
  rcases w.yes e with ⟨rfl,_,_⟩|⟨hs,hT,_⟩
  · simpa [leftCount] using init a b
  have he : 2 ≤ s := by unfold branch at e;omega
  simp only [leftCount,Nat.ne_of_gt hs,↓reduceIte]
  constructor
  · simp;omega
  · intro hl;omega
  intro _
  simp [run_get _ _ Nat.one_pos];omega

theorem add (w : Sync a s p T)
    (f : 0 < s → b = 0 → T.get 1 = v → T.len ≤ 1)
    (g : s = 1 → b = 0 → v = a) :
    Sync v (s+b) b (T.push v b) := by
  have ha := w.empty
  constructor
  · rw [len_push];omega
  · intro hs
    rw [len_push]
    by_cases hb : b = 0
    · have hh := w.once (by omega)
      rw [T.back (by omega : b < 1),g (by omega) hb]
      simp [hb,hh.1,hh.2]
    rw [T.front Nat.one_pos (by omega : 1 ≤ b)];omega
  intro hs
  rw [len_push]
  by_cases hb : b = 0
  · have h' := f (by omega) hb
    rw [T.back (by omega : b < 1),hb,Nat.sub_zero];omega
  rw [T.front Nat.one_pos (by omega : 1 ≤ b)];omega

theorem right (w : Sync a s p T) (e : branch s p b) (lt : a < v) (le : T.get 1 ≤ a) :
    Sync v (s+b) b (T.push v b) :=
  w.add (by omega) (by unfold branch at e;omega)

theorem stay (w : Sync a s p T) (e : ¬branch s p b) :
    Sync a (s+b) b (T.push a b) :=
  w.add (fun _ _ => (w.no e).2) (fun _ _ => rfl)

end Sync
end Tail
end BM.Table.Rise
