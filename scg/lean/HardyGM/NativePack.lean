import HardyGM.NativeFGH
import HardyLower

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

variable {n j m k : ℕ} {x y b a : F} {u v : Trees} {f : ℕ → ℕ}

/-- Use the argument of the endpoint's nth expansion as a common
prefix. Appending an index to it takes one pending call to one tree. -/
def base (n : ℕ) := crown 1 ++ frame 1 (frame 2 (climb 3 S (n+1)))
def job (n : ℕ) (u : Trees) := one lo (base n ++ u.val)

theorem base_eq (n : ℕ) : first n = one lo (base n) := by
  rw [first,outside_run]
  rfl

theorem base_norm (n : ℕ) : Physical (one lo (base n)) := by
  rw [← base_eq]
  exact (first_rooted n).1

theorem base_hi (n : ℕ) : Hi ↑(1:ℕ) (base n) :=
  all_cat.mpr ⟨(hi_crown _).mono le_top,all_one.mpr le_rfl⟩

theorem bounded_walk (h : u.val ≤ first n) (w : Walk lo u.val lo b) :
    b ≤ base n := by
  rw [base_eq] at h
  have e := u.property.1.under_of_le h
  obtain ⟨i,c,l,d,tc⟩ := w.exists_root (all_and.mpr ⟨e,u.property.1.all⟩)
  obtain rfl : i = lo := le_antisymm (idx_le d.1) l
  have r := one_le_one.mp d.1
  rcases tc with ⟨_,rfl⟩|t
  · exact r
  have g : F.Box 0 c := d.2.1
  exact (g.smaller t).le.trans r

theorem job_normal (h : u.val ≤ first n) : Rooted (job n u) := by
  have t := (base_norm n).args.cat_cut u.property.1 (base_hi n)
    (u.property.2.lo (coe_lt_succ 0))
  have w := (base_norm n).box
  have eq : (base n ++ u.val).hdTop = (base n).hdTop :=
    high_cat_of_lo (u.property.2.lo (WithTop.coe_lt_top _))
  refine ⟨norm_one.mpr ⟨shape_coe.mpr (box_of_all t ?_ (eq.le.trans w.cap)
    (eq.le.trans w.limit) ?_),t⟩,all_one.mpr le_rfl⟩
  · rw [eq]
    refine all_cat.mpr ⟨w.all,u.property.2.imp (fun i a g => Or.inr
      ⟨g.trans (coe_le_succ _),fun _ r => ?_⟩)⟩
    exact ((coe_lt_succ 0).not_ge (r ▸ g)).elim
  · intro z g
    rcases walk_cat.mp g with a|a
    · exact (w.smaller a).trans_le le_cat
    have e : u.val ≠ nil := fun v => not_walk_nil (v ▸ a)
    exact (bounded_walk h a).trans_lt (lt_cat.mpr e)

theorem job_ceiling (h : u.val ≤ first n) : Ceiling (n+3) (job n u) := by
  have t := ceiling_first n
  have c : Ceiling (n+3) u.val := by
    rcases h.lt_or_eq with l|l
    · exact below_first n u.property l
    exact l.symm ▸ t
  rw [base_eq] at t
  refine ⟨ceiling_cat.mpr ⟨t.args,c⟩,ceiling_nil,?_⟩
  intro p e hp
  have : 0 = p := WithTop.coe_eq_coe.mp e
  omega

theorem job_count (n : ℕ) (u : Trees) :
    (job n u).count = 3*n+12+u.val.count := by
  have h := first_count n
  rw [base_eq,count_one] at h
  rw [job,count_one,count_cat]
  omega

/-- A pending list records a composition of fast-growing functions. -/
inductive Pending (n : ℕ) : F → (ℕ → ℕ) → Prop
  | done : Pending n nil id
  | add {x : F} {f : ℕ → ℕ} (u : Trees) (h : u.val ≤ first n) (p : Pending n x f) :
      Pending n (x ++ job n u) (fun m => f (fast u m))

theorem Pending.many (p : Pending n x f) (h : u.val ≤ first n) (k : ℕ) :
    Pending n (x ++ tiles lo (base n ++ u.val) k) (fun m => f (repeatFrom (fast u) k m)) := by
  induction k with
  | zero => simpa only [tiles_zero,cat_nil,repeatFrom] using p
  | succ k ih =>
    rw [repeat_last]
    exact .add u h ih

#print axioms job_normal
#print axioms job_ceiling
#print axioms Pending.many

end Native
end
end SCG.Hardy
