import HardyReserve
import HardyReach

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

/-- In the successor case run the predecessor n+1 times. At a limit use
the actual nth expansion once. The index zero is the empty forest. -/
def copies (x : F) (n : ℕ) := n*tick x+1

def fast : Trees → ℕ → ℕ :=
  (inferInstance : IsWellOrder _ treeLT).wf.fix (C := fun _ => ℕ → ℕ)
    (fun x rec n => if h : x.val = nil then n+1 else
      repeatFrom (rec (go x h n) (go_lt x h n)) (copies x.val n) n)

/-- F at the endpoint matrix, with the native zero-based BM4 expansion. -/
def endpoint (n : ℕ) := fast ⟨first n,first_rooted n⟩ n

variable {x y a : F} {f : ℕ → F} {u v : Trees} {n m : ℕ}

theorem fast_rec (x : Trees) (n : ℕ) :
    fast x n = if h : x.val = nil then n+1 else
      repeatFrom (fast (go x h n)) (copies x.val n) n := by
  rw [fast,WellFounded.fix_eq]

theorem zero (e : u.val = nil) (n : ℕ) : fast u n = n+1 := by
  rw [fast_rec,dite_eq_left e]

theorem by_plan (e : Rooted x) (p : Plan x f) (n : ℕ) :
    fast ⟨x,e⟩ n = repeatFrom (fast ⟨f n,p.rooted e n⟩) (copies x n) n := by
  have v : x ≠ nil := ne_of_gt (nil_le.trans_lt (p.lt n))
  have j : go ⟨x,e⟩ v n = ⟨f n,p.rooted e n⟩ :=
    Subtype.ext (congrFun (plan_unique e (picked ⟨x,e⟩ v) p) n)
  rw [fast_rec,dite_eq_right v,j]

theorem succ (e : Rooted (a ++ leaf 0)) (n : ℕ) :
    fast ⟨a ++ leaf 0,e⟩ n = repeatFrom (fast ⟨a,preserve_delete e⟩) (n+1) n := by
  rw [by_plan e (.zero a),copies,tick_one,Nat.mul_one]

theorem lim (e : Rooted x) (s : Sweep x f) (n : ℕ) :
    fast ⟨x,e⟩ n = fast ⟨f n,s.rooted e n⟩ n := by
  rw [by_plan e (.copy s),copies,tick_zero e s,Nat.mul_zero]
  rfl

theorem above (u : Trees) (n : ℕ) : n < fast u n := by
  induction u using (inferInstance : IsWellOrder _ treeLT).wf.induction generalizing n with
  | h x ih =>
    rw [fast_rec]
    split
    · exact Nat.lt_succ_self n
    next e =>
      have h := ih _ (go_lt x e n)
      exact (h n).trans_le (repeatFrom.up h _ _)

theorem descend (e : v ≤ u) (size : v.val.count ≤ n) : fast v n ≤ fast u n := by
  induction u using (inferInstance : IsWellOrder _ treeLT).wf.induction with
  | h x ih =>
    rcases e.lt_or_eq with l|rfl
    · have z : x.val ≠ nil := (nil_le.trans_lt (show v.val < x.val from l)).ne'
      have r : v ≤ go x z n := step_covers (picked x z) x.property v.property l size
      rw [fast_rec x,dite_eq_right z]
      exact (ih _ (go_lt x z n) r).trans (repeatFrom.up (above _) _ _)
    exact le_rfl

theorem enter (v : Trees) (size : v.val.count ≤ n) : fast v n ≤ endpoint n :=
  descend (u := ⟨first n,first_rooted n⟩) (regular_first v.property size).le size

theorem bump_root (s : ℕ) (r : Rooted x) : Rooted (bump s x) := by
  refine ⟨bump_phys _ r.1,?_⟩
  induction s with
  | zero => exact r.2
  | succ s ih => exact all_cat.mpr ⟨ih,all_one.mpr le_rfl⟩

def shift (x : Trees) (s : ℕ) : Trees := ⟨bump s x.val,bump_root _ x.property⟩
def finiteIndex (s : ℕ) := shift ⟨nil,norm_nil,all_nil⟩ s

theorem shift_succ (x : Trees) (s n : ℕ) :
    fast (shift x (s+1)) n = repeatFrom (fast (shift x s)) (n+1) n :=
  succ (a := bump s x.val) (bump_root (s+1) x.property) n

theorem finite_eq (s : ℕ) : fast (finiteIndex s) = pulse s := by
  induction s with
  | zero => exact funext (zero rfl)
  | succ s ih =>
    funext n
    rw [finiteIndex,shift_succ,← finiteIndex,ih]
    rfl

#print axioms zero
#print axioms succ
#print axioms lim
#print axioms finite_eq
#print axioms enter

open YesMetaZFC.BMS StabilityFrame

/-- These are the actual arrays produced by BM4. The index is not
increased or replaced by an auxiliary cofinal sequence. -/
theorem endpoint_array (n : ℕ) :
    (concrete ⟨first n,first_rooted n⟩).val.val = Endpoint.matrix.val.expand n := by
  apply ValidArray.ext
  rw [ValidArray.raw_expand,crest_eq,expand_crest]
  exact concrete_rep _

theorem step_array (u : Trees) (z : u.val ≠ nil) (n : ℕ) :
    (concrete (go u z n)).val.val = (concrete u).val.val.expand n := by
  apply ValidArray.ext
  rw [ValidArray.raw_expand,show (concrete u).val.val.raw = u.val.rawWord from concrete_rep u,
    (picked u z).expansion u.property n]
  exact concrete_rep (go u z n)

theorem initial_one (u : Trees) : fast u 0 = 1 := by
  induction u using (inferInstance : IsWellOrder _ treeLT).wf.induction with
  | h x ih =>
    rw [fast_rec]
    split
    · rfl
    next e =>
      rw [copies,Nat.zero_mul]
      exact ih _ (go_lt x e 0)

theorem endpoint_zero : endpoint 0 = 1 := initial_one _

#print axioms endpoint_array
#print axioms step_array
#print axioms endpoint_zero

end Native
end
end SCG.Hardy
