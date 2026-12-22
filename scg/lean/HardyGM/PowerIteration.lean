import HardyGM.PowerCost

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

variable {b f g k : ℕ → ℕ}

theorem fits_nonempty (x y : ℕ) : ∃ a, Fits x y a :=
  ⟨y+1,fun _ _ p _ => (Nat.le_of_succ_le p).trans (Nat.le_pow (Nat.succ_pos _))⟩

/-- The least possible local exponent also bounds the minimum allowed base. -/
def degree (x y : ℕ) := Nat.find (fits_nonempty x y)

theorem degree_ok (x y : ℕ) : Fits x y (degree x y) := Nat.find_spec _

theorem degree_le {x y a : ℕ} (u : Fits x y a) : degree x y ≤ a := Nat.find_min' _ u

/-- Choosing the most expensive step separately for each outer argument
produces a single elementary exponent for the whole path. -/
theorem on_path (q : ℕ → ℕ → ℕ)
    (step : ∀ i : ℕ → ℕ, (∀ n, i n ≤ k n) →
      Mild (fun n => Max.max (b n) (q n (i n))) (fun n => q n (i n+1))) :
    ∃ a, Elementary a ∧ ∀ n i, i ≤ k n → Fits (Max.max (b n) (q n i)) (q n (i+1)) (a n) := by
  let d n i := degree (Max.max (b n) (q n i)) (q n (i+1))
  choose x u v using fun n => Finset.exists_max_image (Finset.range (k n+1)) (d n)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨a,r,s⟩ := step x (fun n => Nat.le_of_lt_succ (Finset.mem_range.mp (u n)))
  refine ⟨a,r,fun n i l => (degree_ok _ _).more ?_⟩
  exact (v n i (Finset.mem_range.mpr (Nat.lt_succ_of_le l))).trans (degree_le (s n))

theorem Mild.loop (q : ℕ → ℕ → ℕ)
    (init : Mild b (fun n => q n 0)) (count : Elementary k)
    (step : ∀ i : ℕ → ℕ, (∀ n, i n ≤ k n) →
      Mild (fun n => Max.max (b n) (q n (i n))) (fun n => q n (i n+1))) :
    Mild b (fun n => q n (k n)) := by
  obtain ⟨a,r,h⟩ := on_path q step
  obtain ⟨d,p,j⟩ := init
  let c n := a n + d n + 2
  have w : Elementary c := (r.add p).add (Elementary.const 2)
  refine ⟨_,w.pow (count.add (Elementary.const 1)),fun n t ht
      (l : c n^(k n+1) ≤ t) hb => ?_⟩
  have le : c n ≤ t := (Nat.le_pow (Nat.succ_pos _)).trans l
  have ca : a n ≤ c n := by unfold c; omega
  have cd : d n ≤ c n := by unfold c; omega
  have cp : 0 < c n := by unfold c; omega
  suffices u : ∀ i ≤ k n, q n i ≤ t^(c n^(i+1)) from u _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [pow_one]
    exact (j n).more cd t ht le hb
  | succ i ih =>
    intro g
    have z := ih (Nat.le_of_succ_le g)
    have high : t ≤ t^(c n^(i+1)) := Nat.le_pow (Nat.pow_pos cp)
    have u := (h n i (Nat.le_of_succ_le g)).more ca _
      (ht.trans high) (le.trans high) (max_le (hb.trans high) z)
    rw [Nat.pow_succ (c n) (i+1),Nat.pow_mul]
    exact u

open Rates.Size
variable {X Y : Type} [Rates.Size X] [Rates.Size Y]
  {s : ℕ → X} {t : ℕ → Y} {r : ℕ → X × Y}

def Soft (b : ℕ → ℕ) (s : ℕ → X) := Mild b (fun n => tupleSize (s n))

namespace Soft

theorem fixed (b : ℕ → ℕ) (x : X) : Soft b (fun _ => x) := Mild.const b (tupleSize x)
theorem pair (a : Soft b s) (c : Soft b t) : Soft b (fun n => (s n,t n)) := Mild.max a c
theorem left (a : Soft b r) : Soft b (fun n => (r n).1) :=
  Mild.of_le a (fun _ => le_max_left ..)
theorem right (a : Soft b r) : Soft b (fun n => (r n).2) :=
  Mild.of_le a (fun _ => le_max_right ..)
theorem entry (a : Soft b k) : Mild b k := a
theorem of_nat (a : Mild b k) : Soft b k := a

def scope (b : ℕ → ℕ) (s : ℕ → X) (n : ℕ) := Max.max (b n) (tupleSize (s n))

theorem state (b : ℕ → ℕ) (s : ℕ → X) : Soft (scope b s) s :=
  (Mild.base _).of_le fun _ => le_max_right ..

theorem loop (q : ℕ → ℕ → X) (init : Soft b (fun n => q n 0)) (count : Elementary k)
    (step : ∀ i : ℕ → ℕ, (∀ n, i n ≤ k n) →
      Soft (scope b (fun n => q n (i n))) (fun n => q n (i n+1))) :
    Soft b (fun n => q n (k n)) :=
  Mild.loop (fun n i => tupleSize (q n i)) init count step

end Soft

theorem Mild.lift (a : Mild b f) (s : ℕ → X) : Mild (Soft.scope b s) f :=
  a.widen fun _ => le_max_left ..

#print axioms Mild.loop
#print axioms Soft.loop

end Estimate
end
end SCG.Hardy
