import HardyGM.PowerDegree
import HardyGM.MarginLoop

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

/-- A tower of twos with height at most a constant times (n+1)^16. -/
def Short (f : ℕ → ℕ) := ∃ p, Degree 16 p ∧ ∀ n, f n ≤ tower (p n) n

open Initial
variable {f g h k p : ℕ → ℕ}

namespace Short

theorem elem (a : Elementary f) : Short f := by
  obtain ⟨j,v⟩ := a
  exact ⟨_,Degree.const 16 j,v⟩

theorem const (c : ℕ) : Short (fun _ => c) := elem (Elementary.const c)
theorem var : Short (fun n => n) := elem Elementary.var

theorem of_le (h : Short f) (e : ∀ n, g n ≤ f n) : Short g := by
  obtain ⟨p,w,z⟩ := h
  exact ⟨p,w,fun n => (e n).trans (z n)⟩

theorem exp (h : Short f) : Short (fun n => 2^(f n)) := by
  obtain ⟨p,w,z⟩ := h
  exact ⟨_,w.add (Degree.const 16 1),fun n => Nat.pow_le_pow_right Nat.zero_lt_two (z n)⟩

theorem add (a : Short f) (b : Short g) : Short (fun n => f n+g n) := by
  obtain ⟨p,r,u⟩ := a
  obtain ⟨q,s,v⟩ := b
  have x : Short (fun n => tower (p n+q n) n) := ⟨_,r.add s,fun _ => le_rfl⟩
  refine x.exp.exp.of_le fun n => ?_
  let t := tower (p n+q n) n
  have e : f n ≤ t := (u n).trans (tower.height (Nat.le_add_right ..) _)
  have d : g n ≤ t := (v n).trans (tower.height (Nat.le_add_left ..) _)
  refine (show f n+g n ≤ 2^(t+1) from ?_).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two Nat.lt_two_pow_self)
  have : t < 2^t := Nat.lt_two_pow_self
  rw [Nat.pow_succ]
  omega

theorem mul (a : Short f) (b : Short g) : Short (fun n => f n*g n) := by
  refine (a.add b).exp.of_le fun n => ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem pow (a : Short f) (b : Short g) : Short (fun n => f n^g n) := by
  refine (a.mul b).exp.of_le fun n => ?_
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem max (a : Short f) (b : Short g) :
    Short (fun n => Max.max (f n) (g n)) :=
  (a.add b).of_le (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem sub (a : Short f) (g : ℕ → ℕ) : Short (fun n => f n-g n) :=
  a.of_le (fun _ => Nat.sub_le ..)

theorem comp (a : Short f) (b : Degree 1 p) : Short (fun n => f (p n)) := by
  obtain ⟨g,h,t⟩ := a
  obtain ⟨c,q⟩ := b.elem
  exact ⟨_,(Degree.const 16 c).add (h.comp b),fun n =>
    (t _).trans ((tower.rise _ (q n)).trans_eq (tower.compose ..))⟩

theorem pulse_bound (a : Short f) : ∃ p, Degree 16 p ∧ ∀ n, f n ≤ pulse 3 (p n) := by
  obtain ⟨h,c,b⟩ := a
  have e (d n : ℕ) : tower d n ≤ repeatFrom (pulse 2) d n := by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [tower.succ,repeatFrom.last]
      exact (Nat.pow_le_pow_right Nat.zero_lt_two ih).trans (pulse.exp le_rfl _)
  refine ⟨_,c.add (Degree.var 16 (by decide)),fun n => (b n).trans ((e _ _).trans ?_)⟩
  exact repeatFrom.shift (pulse.above _) (pulse.mono _)
    (by omega : h n ≤ h n+n+1) (Nat.le_add_left ..)

theorem limit (a : Short f) : Limit 1 f := by
  obtain ⟨p,g,w⟩ := pulse_bound a
  exact ((Limit.one 1).comp (Limit.elementary 1 g.elem)).of_le w

end Short

open Rates.Size
variable {X Y : Type} [Rates.Size X] [Rates.Size Y]
  {s : ℕ → X} {t : ℕ → Y} {r : ℕ → X × Y}

def Brief (s : ℕ → X) := Short (fun n => tupleSize (s n))

namespace Brief
theorem of_nat (u : Short f) : Brief f := u
theorem entry (u : Brief f) : Short f := u
theorem pair (u : Brief s) (v : Brief t) : Brief (fun n => (s n,t n)) := Short.max u v
theorem left (u : Brief r) : Brief (fun n => (r n).1) :=
  Short.of_le u (fun _ => le_max_left ..)
theorem right (u : Brief r) : Brief (fun n => (r n).2) :=
  Short.of_le u (fun _ => le_max_right ..)

theorem recState (init : X) (step : ℕ → ℕ → X → X) (count : ∀ n, k n ≤ p n) (hp : Degree 16 p)
    (price : ∀ (a i : ℕ → ℕ) (x : ℕ → X), Elementary a → Elementary i →
      Elementary (fun n => tupleSize (x n)) →
      Elementary (fun n => tupleSize (step (a n) (i n) (x n)))) :
    Brief (fun n => Nat.rec (motive := fun _ => X) init (step n) (k n)) := by
  let cost (t : ℕ × ℕ × X) := tupleSize (step t.1 t.2.1 t.2.2)
  choose x e b using fun n => Finset.exists_max_image (pool n) cost (nonempty n)
  have l (n) : max (x n).1 (max (x n).2.1 (tupleSize (x n).2.2)) ≤ n := (mem n _).mp (e n)
  have z : Elementary (fun n => cost (x n)) :=
    price (fun n => (x n).1) (fun n => (x n).2.1) (fun n => (x n).2.2)
      (Elementary.var.of_le fun n => (le_max_left ..).trans (l n))
      (Elementary.var.of_le fun n => (le_max_left ..).trans ((le_max_right ..).trans (l n)))
      (Elementary.var.of_le fun n => (le_max_right ..).trans ((le_max_right ..).trans (l n)))
  obtain ⟨c,u⟩ := z
  obtain ⟨r,h⟩ := (hp.elem.add (Elementary.const (tupleSize init)))
  refine ⟨_,(Degree.const 16 r).add (hp.right c),fun n => ?_⟩
  let q (i : ℕ) := Nat.rec (motive := fun _ => X) init (step n) i
  have w : ∀ i ≤ k n, tupleSize (q i) ≤ tower (r+i*c) n := by
    intro i
    induction i with
    | zero =>
      intro _
      exact (show tupleSize init ≤ tower (r+0*c) n by
        rw [Nat.zero_mul,Nat.add_zero]; exact (Nat.le_add_left ..).trans (h n))
    | succ i ih =>
      intro t
      let D := tower (r+i*c) n
      have a₀ : n ≤ D := tower.id_le ..
      have i₀ : i ≤ D := (Nat.le_of_succ_le t).trans ((count n).trans
        (((Nat.le_add_right ..).trans (h n)).trans (tower.height (Nat.le_add_right ..) _)))
      have v := b D (n,i,q i) ((mem _ _).mpr (max_le a₀ (max_le i₀ (ih (by omega)))))
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact v.trans ((u D).trans_eq (tower.compose ..))
  exact (w _ le_rfl).trans (tower.height
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (count n)) _) _)

end Brief

#print axioms Short.pulse_bound
#print axioms Brief.recState

end Estimate
end
end SCG.Hardy
