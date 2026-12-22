import SCGTier

namespace SCG.Tower
noncomputable section
open F
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
namespace Tier

inductive Valid : Tier → Prop where
  | base {j : ℕ} : 2 ≤ j → Valid (.base j)
  | push {k : Tier} {p d : ℕ} {a : F} : Valid k → k.floor ≤ p → p ≤ k.bound + 1 →
      p ≤ d → a < k.colour → Valid (k.push p d a)

theorem Prefix.valid (h : Prefix k t) (v : t.Valid) : k.Valid := by
  induction h with
  | self => exact v
  | more _ _ ih => cases v with | push g => exact ih g

theorem Prefix.floor (h : Prefix k t) (v : t.Valid) : k.floor ≤ t.floor := by
  induction h with
  | self => exact le_rfl
  | more _ _ ih => cases v with | push g l => exact (ih g).trans l

theorem Prefix.colour (h : Prefix k t) (v : t.Valid) : t.colour ≤ k.colour := by
  induction h with
  | self => exact le_rfl
  | more _ _ ih => cases v with | push g _ _ _ l => exact l.le.trans (ih g)

theorem Deep.colour (h : Deep k t) (v : t.Valid) : t.colour < k.colour := by
  obtain ⟨a,b⟩ := h
  cases a with
  | self => exact (lt_irrefl _ b).elim
  | more g _ => cases v with | push c _ _ _ d => exact d.trans_le (Prefix.colour g c)

theorem Valid.cap (v : k.Valid) : k.colour ≤ S := by
  induction v with
  | base => exact le_rfl
  | push _ _ _ _ l ih => exact l.le.trans ih

theorem Valid.ordinary (v : k.Valid) (m : k.special = false) : k.colour < S := by
  cases v with
  | base => cases m
  | push h _ _ _ l => exact l.trans_le h.cap

theorem Valid.min (v : k.Valid) : 2 ≤ k.floor := by
  induction v with
  | base => exact le_rfl
  | push _ l _ _ _ ih => exact ih.trans l

def cut : Tier → ℕ → Tier
  | .base j,_ => .base j
  | .push k q n a,p => if p < q then k.cut p else k.push q n a

theorem cut_prefix (k : Tier) (p : ℕ) : Prefix (k.cut p) k := by
  induction k with
  | base => exact .refl _
  | push k q n a ih =>
    rw [cut]
    split
    · exact ih.add
    exact .refl _

theorem cut_floor (k : Tier) (m : 2 ≤ p) : (k.cut p).floor ≤ p := by
  induction k with
  | base => exact m
  | push k q n a ih =>
    rw [cut]
    split
    · exact ih
    exact Nat.le_of_not_gt (by assumption)

theorem cut_bound (h : k.Valid) (l : p ≤ k.bound + 1) : p ≤ (k.cut p).bound + 1 := by
  induction h with
  | base => exact l
  | push g _ e _ _ ih =>
    rw [cut]
    split
    · exact ih ((show p < _ by assumption).le.trans e)
    exact l

def width (k : Tier) (p : ℕ) := (k.cut p).wire p

theorem width_small (v : k.Valid) (l : p ≤ k.bound + 1) :
    k.width p < (k.cut p).inner := wire_lt (cut_bound v l)

theorem width_lt (v : k.Valid) (l : p ≤ k.bound + 1) : k.width p < k.inner :=
  (width_small v l).trans_le (cut_prefix k p).le

theorem width_eq (v : k.Valid) (l : p ≤ k.bound + 1) (m : q ≤ k.bound + 1)
    (e : k.width p = k.width q) : p = q := by
  have h : k.cut p = k.cut q := by
    by_contra ne
    rcases (cut_prefix k p).chain (cut_prefix k q) with b|b
    · exact (width_small v l).not_ge
        ((b.strict ne).trans (((k.cut q).wire_gt q).le.trans e.ge))
    exact (width_small v m).not_ge
      ((b.strict (Ne.symm ne)).trans (((k.cut p).wire_gt p).le.trans e.le))
  rw [width,width,h,wire,wire] at e
  omega

#print axioms width_eq
end Tier

end
end SCG.Tower
