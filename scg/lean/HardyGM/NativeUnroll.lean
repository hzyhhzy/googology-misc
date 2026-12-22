import HardyGM.NativePack

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

variable {n j m k : ℕ} {x y b a : F} {u v : Trees} {f : ℕ → ℕ}

theorem stack_count {p : ℕ → F} (h : Plan a p) (r : Rooted a) (n m : ℕ) :
    (tiles lo (base n ++ p m) (copies a m)).count ≤
      (one lo (base n ++ a)).count*(m+1) := by
  rw [tile_count,count_one,count_cat,count_cat]
  cases h with
  | zero t =>
    rw [copies,tick_one,Nat.mul_one,count_cat]
    dsimp only
    exact Nat.mul_le_mul_right _ (by omega)
  | copy q =>
    rw [copies,tick_zero r q,Nat.mul_zero,Nat.mul_one,Nat.add_mul,Nat.add_mul]
    have a := step_size (.copy q) m
    have b : (base n).count ≤ (base n).count * (m+1) := Nat.le_mul_of_pos_right (base n).count (Nat.succ_pos m)
    omega

theorem replace_lt (n : ℕ) (v : y < x) (m : ℕ) :
    tiles lo (base n ++ y) (copies x m) < one lo (base n ++ x) := by
  rw [copies,tiles_succ]
  exact lt_arg (cat_lt_cat.mpr v)

theorem Pending.step (p : Pending n x f) (r : Rooted x) (m : ℕ) :
    f m = m ∨ ∃ y g k, Pending n y g ∧ Rooted y ∧ y < x ∧
      y.count ≤ x.count*(m+1) ∧ k ≤ m+1 ∧ f m = g k := by
  cases p with
  | done => exact .inl rfl
  | @add x f u h t =>
    right
    by_cases e : u.val = nil
    · refine ⟨x,f,m+1,t,prefix_root r,lt_cat.mpr (by simp [job,one]),?_,le_rfl,?_⟩
      · rw [count_cat]
        exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      · exact congrArg f (zero e m)
    let v := go u e m
    let c := copies u.val m
    let y := tiles lo (base n ++ v.val) c
    have l : v.val < u.val := go_lt u e m
    have d : v.val ≤ first n := l.le.trans h
    have a : y < job n u := replace_lt n l m
    have s : x ++ y < x ++ job n u := cat_lt_cat.mpr a
    have w : Physical (x ++ y) := r.1.shorten (physical_tiles (job_normal d).1 _) a.le
    refine ⟨x ++ y,_,m,t.many d c,⟨w,w.atMost_mono s.le r.2⟩,s,?_,Nat.le_succ _,?_⟩
    · rw [count_cat,count_cat,Nat.add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        (stack_count (picked u e) u.property n m)
    · dsimp only
      rw [fast_rec,dite_eq_right e]

variable {B : Builder n}

/-- A transition emits a strictly smaller term, even when a successor
starts many calls. Only finishing a zero-index call increments m. -/
theorem landing_fast (fit : FitBuilder B) (x : Slice n) (p : n ≤ j) (q : m ≤ j)
    (r : x.val.val.count ≤ pace j) (e : Pending n x.val.val f) :
    ∃ t : List (Slice n), Falling t ∧ (∀ y ∈ t, y ≤ x) ∧
      Quota charge j (t.map B.encode) ∧ f m ≤ m+t.length := by
  induction x using (inferInstance : IsWellOrder _ (sliceLT n)).wf.induction
      generalizing f m j with
  | h x ih =>
    rcases e.step x.val.property m with z|⟨v,g,k,a,b,l,d,w,u⟩
    · exact ⟨[],by simp [Falling],by simp,trivial,by simp [z]⟩
    let y : Slice n := ⟨⟨v,b⟩,ceiling_down x.val.property b l x.property⟩
    have g' : y < x := l
    have v' : y.val.val.count ≤ pace (j+1) :=
      d.trans ((Nat.mul_le_mul r (Nat.succ_le_succ q)).trans (pace_step j))
    obtain ⟨t,c,s,o,h⟩ := ih y g' (j := j+1) (m := k) (by omega) (by omega) v' a
    refine ⟨x::t,List.pairwise_cons.mpr ⟨fun v h => (s _ h).trans_lt g',c⟩,?_,?_,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      exact (s _ h).trans g'.le
    · have e : n ≤ pace j := (show n ≤ 3*j+12 by omega).trans (pace_base j)
      exact ⟨Builder.encode_size fit e x r,o⟩
    rw [List.length_cons]
    omega

#print axioms Pending.step
#print axioms landing_fast

end Native
end
end SCG.Hardy
