import HardyGM.State

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Rates
namespace Estimate

/-- The varying state b is allowed polynomial growth. The degree and the
coefficients may themselves have elementary dependence on the outer input. -/
def Fits (b y a : ℕ) := ∀ t, 2 ≤ t → a ≤ t → b ≤ t → y ≤ t^a
def Mild (b f : ℕ → ℕ) := ∃ a, Elementary a ∧ ∀ n, Fits (b n) (f n) (a n)

variable {b f g h k : ℕ → ℕ} {u v a d : ℕ}

theorem Fits.more (w : Fits u v a) (e : a ≤ d) : Fits u v d :=
  fun t l p r => (w _ l (e.trans p) r).trans (Nat.pow_le_pow_right (by omega) e)

namespace Mild

theorem base (b : ℕ → ℕ) : Mild b b :=
  ⟨_,Elementary.const 1,fun _ t _ _ p => p.trans_eq (pow_one t).symm⟩

theorem elem (b : ℕ → ℕ) (e : Elementary f) : Mild b f := by
  refine ⟨_,e.add (Elementary.const 1),fun n t l p _ => ?_⟩
  exact le_trans (by omega : f n ≤ t) (Nat.le_pow (Nat.succ_pos _))

theorem const (b : ℕ → ℕ) (c : ℕ) : Mild b (fun _ => c) := elem b (Elementary.const c)

theorem of_le (e : Mild b f) (q : ∀ n, g n ≤ f n) : Mild b g := by
  obtain ⟨a,r,w⟩ := e
  exact ⟨a,r,fun n t l p i => (q n).trans (w n t l p i)⟩

theorem widen (e : Mild b f) (p : ∀ n, b n ≤ g n) : Mild g f := by
  obtain ⟨a,r,w⟩ := e
  exact ⟨a,r,fun n t l v i => w n t l v ((p _).trans i)⟩

theorem small (e : Mild b f) (d : Elementary b) : Elementary f := by
  obtain ⟨a,r,w⟩ := e
  refine (((d.add r).add (Elementary.const 2)).pow r).of_le fun n => ?_
  exact w n _ (by omega) (by omega) (by omega)

theorem joint (a : Mild b f) (d : Mild b g) :
    ∃ c, Elementary c ∧ ∀ n, Fits (b n) (f n) (c n) ∧ Fits (b n) (g n) (c n) := by
  obtain ⟨i,h,t⟩ := a
  obtain ⟨j,e,r⟩ := d
  exact ⟨_,h.add e,fun n => ⟨(t n).more (Nat.le_add_right ..),
    (r n).more (Nat.le_add_left ..)⟩⟩

theorem max (a : Mild b f) (d : Mild b g) :
    Mild b (fun n => Max.max (f n) (g n)) := by
  obtain ⟨c,w,y⟩ := joint a d
  exact ⟨c,w,fun n t l p i => max_le ((y n).1 t l p i) ((y n).2 t l p i)⟩

theorem add (a : Mild b f) (d : Mild b g) : Mild b (fun n => f n+g n) := by
  obtain ⟨c,w,y⟩ := joint a d
  refine ⟨_,w.add (Elementary.const 1),fun n t l (p : c n+1 ≤ t) i => ?_⟩
  have e := Nat.add_le_add ((y n).1 t l (by omega) i) ((y n).2 t l (by omega) i)
  rw [← Nat.mul_two] at e
  rw [Nat.pow_succ]
  exact e.trans (Nat.mul_le_mul_left _ l)

theorem mul (a : Mild b f) (d : Mild b g) : Mild b (fun n => f n*g n) := by
  obtain ⟨c,w,y⟩ := joint a d
  refine ⟨_,w.add w,fun n t l (p : c n+c n ≤ t) i => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ((y n).1 t l (by omega) i) ((y n).2 t l (by omega) i)

theorem pow (a : Mild b f) (d : Elementary g) : Mild b (fun n => f n^g n) := by
  obtain ⟨c,w,y⟩ := a
  refine ⟨_,w.mul (d.add (Elementary.const 1)),fun n t l (p : c n*(g n+1) ≤ t) i => ?_⟩
  have r := y n t l ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans p) i
  exact (Nat.pow_le_pow_left r _).trans ((Nat.pow_mul ..).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ _))))

theorem sub (a : Mild b f) (g : ℕ → ℕ) : Mild b (fun n => f n - g n) :=
  a.of_le (fun _ => Nat.sub_le ..)

theorem div (a : Mild b f) (g : ℕ → ℕ) : Mild b (fun n => f n / g n) :=
  a.of_le (fun _ => Nat.div_le_self ..)

end Mild

#print axioms Mild.small
#print axioms Mild.pow

end Estimate
end
end SCG.Hardy
