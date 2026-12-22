import HardyGM.State
import GraphMinor.GM12.Section3Theorem

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor.GM12
open Size

abbrev BoundFn := ℕ → ℕ → ℕ → ℕ → ℕ

def LowV (V : BoundFn) : Prop :=
  ∀ {a b t z : ℕ → ℕ}, Elementary a → Elementary b → Elementary t → Elementary z →
    Elementary (fun n => V (a n) (b n) (t n) (z n))

def GoodV (V : BoundFn) : Prop :=
  ∀ {a b t z : ℕ → ℕ}, Tame a → Tame b → Tame t → Tame z →
    Tame (fun n => V (a n) (b n) (t n) (z n))

variable {V : BoundFn} {a b d t z : ℕ → ℕ}

theorem LowV.tame (u : LowV V) : GoodV V := by
  intro a b t z ha hb ht hz
  let fee (x : ℕ × ℕ × ℕ × ℕ) := V x.1 x.2.1 x.2.2.1 x.2.2.2
  choose x i j using fun n => Finset.exists_max_image (pool n) fee (nonempty n)
  have e (n) : max (x n).1 (max (x n).2.1 (max (x n).2.2.1 (x n).2.2.2)) ≤ n :=
    (mem n _).mp (i n)
  have r : Elementary (fun n => fee (x n)) :=
    u (Elementary.var.of_le fun n => (le_max_left ..).trans (e n))
      (Elementary.var.of_le fun n => (le_max_left ..).trans ((le_max_right ..).trans (e n)))
      (Elementary.var.of_le fun n => (le_max_left ..).trans
        ((le_max_right ..).trans ((le_max_right ..).trans (e n))))
      (Elementary.var.of_le fun n => (le_max_right ..).trans
        ((le_max_right ..).trans ((le_max_right ..).trans (e n))))
  refine (r.tame.comp (ha.max (hb.max (ht.max hz)))).of_le (fun n => ?_)
  exact j _ (a n,b n,t n,z n) ((mem _ _).mpr le_rfl)

theorem LowV.discs (u : LowV V) : LowV (theorem_3_2_bound V) := by
  intro a b t z ha hb ht hz
  have one := Elementary.const 1
  have two := Elementary.const 2
  have cap {d : ℕ → ℕ} (h : Elementary d) :
      Elementary (fun n => theorem_3_2_sep_bound V (a n) (b n) (d n) (z n)) :=
    let w := (hz.add h).add one
    let r := ((Elementary.const 42).mul w).mul (u ha hb (h.add one) w)
    (two.mul (r.max hz)).add one
  exact (cap ht).max ((two.mul (cap (Elementary.const 3))).add one)

theorem GoodV.discs (u : GoodV V) : GoodV (theorem_3_2_bound V) := by
  intro a b t z ha hb ht hz
  have one := Tame.const 1
  have two := Tame.const 2
  have cap {d : ℕ → ℕ} (h : Tame d) :
      Tame (fun n => theorem_3_2_sep_bound V (a n) (b n) (d n) (z n)) :=
    let w := (hz.add h).add one
    let r := ((Tame.const 42).mul w).mul (u ha hb (h.add one) w)
    (two.mul (r.max hz)).add one
  exact (cap ht).max ((two.mul (cap (Tame.const 3))).add one)

/-- The n chosen in GM19 (15.2), followed by the level B in (15.1). -/
def paintingDepth (V : BoundFn) (a b d t : ℕ) :=
  let η := theorem_3_2_bound V a b d (3*t)
  2*(2*(η+3*t)+16*η+20)

def paintCost (V : BoundFn) (a b d t : ℕ) :=
  5^(2*t+2)*paintingDepth V a b d t

theorem LowV.painting (u : LowV V) : LowV (paintCost V) := by
  intro a b d t ha hb hd ht
  have two := Elementary.const 2
  have q := (Elementary.const 3).mul ht
  have j := u.discs ha hb hd q
  have n := two.mul (((two.mul (j.add q)).add ((Elementary.const 16).mul j)).add
    (Elementary.const 20))
  exact ((Elementary.const 5).pow ((two.mul ht).add two)).mul n

#print axioms LowV.painting
#print axioms LowV.tame
#print axioms GoodV.discs
end Rates

end
end SCG.Hardy
