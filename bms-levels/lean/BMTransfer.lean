import BMPeriod
/-!
A comparison moves to any block, including when the earlier endpoint
is left outside the shifted block. The controller bounds the right probe
strictly at the seam. No probe after that seam can be a first difference.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s : Nat} {P Q : Table h}

structure Aligned (P : Table h) (a b i k : Nat) : Prop where
  live : P.Live
  lt : a < b
  last : b < P.n
  index : i ≤ k
  block : P.root ≤ b ∨ i = 0

namespace Aligned

theorem right (d : P.Aligned a b i k) (ht : 0 < t)
    (ht' : b+i*P.w+t ≤ (P.expand k).n)
    (before : b+t < P.n ∨ b+t = P.n ∧ r < P.top) :
    (P.expand k).p (b+i*P.w+t) r = move P.root (i*P.w) (P.p (b+t) r) := by
  rw [show b+i*P.w+t = b+t+i*P.w by omega] at ht' ⊢
  rcases before with hb | ⟨hb,hr⟩
  · rcases d.block with e | e
    · exact d.live.expand_copy (by omega) hb d.index _
    subst i
    simp [expand_old hb]
  rw [hb] at ht' ⊢
  exact d.live.seam_low (d.live.bound_seam ht') hr

theorem left (d : P.Aligned a b i k) (ht : 0 < t) (hb : b+t ≤ P.n) (r : Nat) :
    let A := move P.root (i*P.w) a
    move A (b+i*P.w-A) ((P.expand k).p (A+t) r) =
      move P.root (i*P.w) (move a (b-a) (P.p (a+t) r)) := by
  have := d.lt
  have ha : a+t < P.n := by omega
  dsimp only
  rcases d.block with e | e
  · by_cases u : a < P.root
    · rw [move_lt u,expand_old ha]
      exact move_right (Nat.le_of_lt u) e _ _
    rw [move_ge (by omega : P.root ≤ a),show a+i*P.w+t = a+t+i*P.w by omega,
      d.live.expand_copy (by omega : P.root < a+t) ha d.index,move_both (by omega) (by omega)]
  subst i
  simp [expand_old ha]

theorem at_seam (d : P.Aligned a b i k)
    (ht' : b+i*P.w+t ≤ (P.expand k).n) (hbt : b+t = P.n) :
    (P.expand k).p (b+i*P.w+t) P.top < move P.root (i*P.w) (P.p (b+t) P.top) := by
  rw [show b+i*P.w+t = P.n+i*P.w by omega] at ht' ⊢
  rw [hbt]
  exact d.live.seam_lt (d.live.bound_seam ht')

theorem stream (d : P.Aligned a b i k)
    (ht' : b+i*P.w+t ≤ (P.expand k).n)
    (st : (P.expand k).Stream (b+i*P.w) t) (hu : x ≤ t) (hb : b+x ≤ P.n) :
    P.Stream b x := by
  intro u hu0 hu'
  have f := st u hu0 (by omega)
  have le : (P.expand k).p (b+i*P.w+u) 1 ≤ move P.root (i*P.w) (P.p (b+u) 1) := by
    have hm : 0 < P.top := d.live
    by_cases c : b+u < P.n ∨ b+u = P.n ∧ 1 < P.top
    · exact Nat.le_of_eq (d.right hu0 (by omega) c)
    rw [show 1 = P.top by omega]
    exact Nat.le_of_lt (d.at_seam (by omega) (by omega))
  exact move_le_iff.mp (Nat.le_trans (move_high P.root (i*P.w) b) (Nat.le_trans f le))

theorem probe (d : P.Aligned a b i k) (v : P.Rival a b)
    (ht' : b+i*P.w+t ≤ (P.expand k).n)
    (st : (P.expand k).Stream (b+i*P.w) t)
    (mt : (P.expand k).Match (move P.root (i*P.w) a) (b+i*P.w) t)
    (er : ∀ j, 0 < j → j < s →
      (P.expand k).p (b+i*P.w+t) j =
        move (move P.root (i*P.w) a) (b+i*P.w-move P.root (i*P.w) a)
          ((P.expand k).p (move P.root (i*P.w) a+t) j))
    (hx : 0 < x) (hx' : x ≤ t) (hb : b+x ≤ P.n) (hr : 0 < r)
    (hrs : x = t → r ≤ s) (hrm : b+x = P.n → r ≤ P.top) :
    move P.root (i*P.w) (P.p (b+x) r) ≤
      move (move P.root (i*P.w) a) (b+i*P.w-move P.root (i*P.w) a)
        ((P.expand k).p (move P.root (i*P.w) a+x) r) := by
  rw [d.left hx hb,move_le_iff]
  apply v x hx hb (d.stream ht' st hx' hb) _ r hr
  · intro j hj hj'
    apply (move_eq_iff (u := P.root) (d := i*P.w)).mp
    rw [← d.left hx hb,← d.right hx (by omega)
      (by omega : b+x < P.n ∨ b+x = P.n ∧ j < P.top)]
    rcases Nat.eq_or_lt_of_le hx' with e | e
    · subst x; exact er j hj (by omega)
    exact mt x hx e j hj
  intro u hu hu' j hj
  apply (move_eq_iff (u := P.root) (d := i*P.w)).mp
  rw [← d.left hu (by omega : b+u ≤ P.n),← d.right hu (by omega) (.inl (by omega))]
  exact mt _ hu (by omega) j hj

theorem rival (d : P.Aligned a b i k) (v : P.Rival a b) :
    (P.expand k).Rival (move P.root (i*P.w) a) (b+i*P.w) := by
  intro t ht ht' st mt s hs er
  have pr := fun {x r : Nat} (hx : 0 < x) (hx' : x ≤ t) (hb : b+x ≤ P.n) (hr : 0 < r) =>
    d.probe v ht' st mt er hx hx' hb hr
  by_cases c : b+t < P.n ∨ b+t = P.n ∧ s < P.top
  · rw [d.right ht ht' c]
    exact pr ht (Nat.le_refl _) (by omega) hs (by omega) (by omega)
  have hb := d.last
  have hm : 0 < P.top := d.live
  have sl := Nat.lt_of_lt_of_le (d.at_seam (t := P.n-b) (by omega) (by omega))
    (pr (x := P.n-b) (by omega) (by omega) (by omega) hm (by omega) (by omega))
  rcases Nat.lt_or_ge (P.n-b) t with he | he
  · rw [mt _ (by omega) he _ hm] at sl
    omega
  rw [show P.n-b = t by omega] at sl
  rcases Nat.eq_or_lt_of_le (show P.top ≤ s by omega) with ee | ee
  · subst s; exact Nat.le_of_lt sl
  rw [er _ hm ee] at sl
  omega

end Aligned
end BM.Table
