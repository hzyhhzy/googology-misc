import BMIntrinsic
import BMCover
/-!
Common continuations. The interval before a is shared. Address a can be
used up to row s, and the two edited prefixes end at p and q. Everything
strictly after those endpoints has the same relative addresses.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z : Nat} {P Q U V : Table h}

def Safe (a s r x : Nat) : Prop := x < a ∨ x = a ∧ (x = 0 ∨ r ≤ s)

theorem Safe.zero (a s r : Nat) : Safe a s r 0 := by unfold Safe; omega

theorem Safe.of_le (ha : x ≤ a) (hr : r ≤ s) : Safe a s r x := by unfold Safe; omega

theorem Safe.limit (e : Safe a s r x) (hx : 0 < x) (h : x = a) : r ≤ s := by
  unfold Safe at e
  omega

theorem Safe.le (e : Safe a s r x) : x ≤ a := by unfold Safe at e; omega

theorem Safe.lower (e : Safe a s r x) (hr : i ≤ r) : Safe a s i x := by
  unfold Safe at e ⊢
  omega

def Link (a s p q r x y : Nat) : Prop :=
  (x = y ∧ Safe a s r x) ∨ ∃ u, 0 < u ∧ x = p+u ∧ y = q+u

namespace Link

theorem inner (hu : 0 < v) : Link a s p q r (p+v) (q+v) := .inr ⟨_,hu,rfl,rfl⟩

theorem fixed (e : Safe a s r x) : Link a s p q r x x := .inl ⟨rfl,e⟩

theorem symm (e : Link a s p q r x y) : Link a s q p r y x := by
  rcases e with ⟨rfl,h⟩|⟨w,h,rfl,rfl⟩
  · exact fixed h
  exact inner h

theorem lower (e : Link a s p q r x y) (hr : i ≤ r) : Link a s p q i x y := by
  rcases e with ⟨rfl,h⟩|w
  · exact fixed (h.lower hr)
  exact .inr w

theorem same (e : Link a s p q r x y) (hp : x ≤ p) : x = y ∧ Safe a s r x := by
  rcases e with w|⟨u,hu,rfl,rfl⟩
  · exact w
  omega

theorem above (e : Link a s p q r x y) (hp : a ≤ p) (hx : p < x) :
    y = q+(x-p) := by
  rcases e with ⟨rfl,d⟩|⟨w,_,rfl,rfl⟩
  · have := d.le; omega
  omega

theorem mono (e : Link a s p q r x y) (f : Link a s p q i k l)
    (hp : a ≤ p) (hq : a ≤ q) : (x ≤ k ↔ y ≤ l) := by
  rcases e with ⟨rfl,d⟩|⟨u,hu,rfl,rfl⟩ <;>
    rcases f with ⟨rfl,d'⟩|⟨w,hw,rfl,rfl⟩
  · exact Iff.rfl
  · have := d.le; omega
  · have := d'.le; omega
  omega

theorem unique (e : Link a s p q r x y) (f : Link a s p q i k y)
    (hp : a ≤ p) (hq : a ≤ q) : x = k :=
  Nat.le_antisymm ((e.mono f hp hq).mpr (Nat.le_refl _))
    ((f.mono e hp hq).mpr (Nat.le_refl _))

theorem pos (e : Link a s p q r x y) : 0 < x ↔ 0 < y := by
  rcases e with ⟨rfl,_⟩|⟨u,hu,rfl,rfl⟩ <;> omega

end Link

structure Slot (P Q : Table h) (a s p q : Nat) : Prop where
  left : a ≤ p
  right : a ≤ q
  le : p ≤ P.n
  ge : q ≤ Q.n
  len : P.n-p = Q.n-q
  fixed : ∀ {x r}, Safe a s r x → P.p x r = Q.p x r
  tail : ∀ {u}, 0 < u → q+u ≤ Q.n → ∀ r, 0 < r →
    Link a s p q r (P.p (p+u) r) (Q.p (q+u) r)

namespace Slot

theorem size (d : Slot P Q a s p q) : P.n+q = Q.n+p := by
  have := d.le
  have := d.ge
  have := d.len
  omega

theorem flip (d : Slot P Q a s p q) : Slot Q P a s q p :=
  ⟨d.right,d.left,d.ge,d.le,d.len.symm,fun e => (d.fixed e).symm,
    fun hu hv r hr => (d.tail hu (by have := d.size; omega) r hr).symm⟩

theorem keep (d : Slot P Q a s p q) (z : Nat) :
    Slot (P.take (p+z)) (Q.take (q+z)) a s p q := by
  have := d.size
  have := d.ge
  have := d.left
  have := d.right
  refine ⟨d.left,d.right,by rw [take_n];omega,by rw [take_n];omega,
    by rw [take_n,take_n];omega,?_,?_⟩
  · intro x r he
    have := he.le
    rw [P.take_p (by omega : x ≤ p+z),Q.take_p (by omega : x ≤ q+z),d.fixed he]
  intro u hu hv r hr
  rw [take_n] at hv
  rw [P.take_p (by omega : p+u ≤ p+z),Q.take_p (by omega : q+u ≤ q+z)]
  exact d.tail hu (by omega) _ hr

theorem at_tail (d : Slot P Q a s p q) (hy : y ≤ Q.n) (hr : 0 < r)
    (link : Link a s p q r x y) : Link a s p q r (P.p x r) (Q.p y r) := by
  rcases link with ⟨rfl,he⟩|⟨w,hw,rfl,rfl⟩
  · rw [← d.fixed he]
    apply Link.fixed
    by_cases h0 : x = 0
    · simpa [h0] using he
    exact .inl (Nat.lt_of_lt_of_le (P.lt (by omega) _) he.le)
  exact d.tail hw hy _ hr

theorem path (d : Slot P Q a s p q) (hy : y ≤ Q.n) (hr : 0 < r)
    (link : Link a s p q r x y) (target : Link a s p q r i j)
    (c : Chain Q r y j) : Chain P r x i := by
  induction c generalizing x with
  | refl =>
    rw [link.unique target d.left d.right]
    exact .refl _
  | step _ ih =>
    exact .step (ih (Nat.le_trans (Q.le _ _) hy) (d.at_tail hy hr link) target)

theorem marked (d : Slot P Q a s p q) (hq : Q.Marked) (hp : (P.take p).Marked) :
    P.Marked := by
  intro x hx r
  by_cases hi : x ≤ p
  · rw [← P.take_p hi,← P.take_p hi]
    exact (hp x (by rw [take_n]; omega) r).pre (P.take_pre _) (by
      rw [take_n];have := (P.take p).le x r;omega)
  by_cases hr : r = 0
  · subst r
    apply Chain.base
    rw [P.base]
    have := P.lt (by omega : 0 < x) (0+1)
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ x by omega)
  have hu : 0 < u := by omega
  have hq' : q+u ≤ Q.n := by have := d.size; omega
  exact d.path (Nat.le_trans (Q.le _ _) hq') (by omega)
    (d.tail hu hq' r (by omega)) ((d.tail hu hq' (r+1) (by omega)).lower (by omega))
    (hq _ hq' _)

end Slot
end BM.Table
