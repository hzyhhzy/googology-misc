import SCGGap

namespace SCG.Tower
noncomputable section
open F
open scoped Classical
/-- Context of a plate. Its priorities reset only when the new node
is strictly below the priority that introduced this level. -/
inductive Tier where
  | base (j : ℕ)
  | push (k : Tier) (q d : ℕ) (a : F)

variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
namespace Tier

def floor : Tier → ℕ
  | .base _ => 2
  | .push _ q _ _ => q

def colour : Tier → F
  | .base _ => S
  | .push _ _ _ a => a

def special : Tier → Bool
  | .base _ => true
  | .push _ _ _ _ => false

def bound : Tier → ℕ
  | .base j => j
  | .push _ _ d _ => d

def inner : Tier → ℕ
  | .base j => 3+j+3
  | .push k _ d _ => k.inner+d+3

def prev : Tier → ℕ
  | .base _ => 3
  | .push k _ _ _ => k.inner

theorem inner_eq (k : Tier) : k.inner = k.prev + k.bound + 3 := by cases k <;> rfl

theorem three (k : Tier) : 3 ≤ k.prev := by
  cases k with
  | base => exact le_rfl
  | push k => change 3 ≤ k.inner; rw [inner_eq]; omega

theorem grows (k : Tier) : k.prev < k.inner := by rw [inner_eq]; omega

theorem more (k : Tier) (q d : ℕ) (a : F) : k.inner < (k.push q d a).inner :=
  (k.push q d a).grows

def wire (k : Tier) (p : ℕ) := k.prev + 1 + p
theorem wire_lt (m : p ≤ k.bound + 1) : k.wire p < k.inner := by
  rw [inner_eq,wire]; omega
theorem wire_gt (k : Tier) (p : ℕ) : k.prev < k.wire p := by unfold wire; omega

inductive Above (p : ℕ) (k : Tier) : Tier → Prop where
  | self : Above p k k
  | more {t : Tier} {q n : ℕ} {a : F} :
      Above p k t → p ≤ q → Above p k (t.push q n a)

def Prefix := Above 0

theorem Prefix.refl (k : Tier) : Prefix k k := Above.self
theorem Above.prefix (h : Above p k t) : Prefix k t := by
  induction h with
  | self => exact Prefix.refl _
  | more _ _ ih => exact Above.more ih (Nat.zero_le _)

theorem Prefix.add (h : Prefix k t) : Prefix k (t.push q n a) := Above.more h (Nat.zero_le _)

theorem Prefix.start (k : Tier) (q n : ℕ) (a : F) : Prefix k (k.push q n a) := (Prefix.refl k).add

theorem Prefix.trans (l : Prefix k t) (r : Prefix t u) : Prefix k u := by
  induction r with
  | self => exact l
  | more _ _ ih => exact Prefix.add ih

theorem Prefix.last (h : Prefix k (t.push q n a)) : k = t.push q n a ∨ Prefix k t := by
  cases h with
  | self => exact Or.inl rfl
  | more g _ => exact Or.inr g

theorem Prefix.le (h : Prefix k t) : k.inner ≤ t.inner := by
  induction h with
  | self => exact le_rfl
  | more _ _ ih => exact ih.trans (Tier.more ..).le

theorem Prefix.strict (h : Prefix k t) (d : k ≠ t) : k.inner ≤ t.prev := by
  cases h with
  | self => exact (d rfl).elim
  | more g _ => exact Prefix.le g

theorem Prefix.lt (h : Prefix k t) (d : k ≠ t) : k.inner < t.inner :=
  (h.strict d).trans_lt (grows _)

theorem Prefix.chain (h : Prefix k t) (l : Prefix u t) : Prefix k u ∨ Prefix u k := by
  induction h with
  | self => exact Or.inr l
  | more _ _ ih =>
    rcases l.last with rfl|w
    · exact Or.inl (Prefix.add (by assumption))
    exact ih w

def Deep (k t : Tier) := Prefix k t ∧ k.inner < t.inner

theorem Prefix.deep (h : Prefix k t) (e : k ≠ t) : Deep k t := ⟨h,h.lt e⟩

theorem Deep.special (g : Deep k t) : t.special = false := by
  obtain ⟨h,e⟩ := g
  cases h with
  | self => exact (lt_irrefl _ e).elim
  | more => rfl

theorem Deep.trans (g : Deep k t) (h : Prefix t u) : Deep k u :=
  ⟨g.1.trans h,g.2.trans_le h.le⟩

theorem Deep.cut (g : Deep k t) (h : Prefix u t) (e : k.inner < u.inner) : Deep k u :=
  ⟨(g.1.chain h).resolve_right (fun p => e.not_ge p.le),e⟩

#print axioms Prefix.chain
end Tier

end
end SCG.Tower
