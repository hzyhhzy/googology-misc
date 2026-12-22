import HardyGM.DirectMarker
import HardyGM.NativeQuartic

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Graph
namespace Start

open Relay Native F

theorem outlay (n : ℕ) : Fintype.card ((palette n).Space unused) +
    2*((n+42)*2)+0 ≤ (94*(n+43))^2 := by
  rw [control_size,← guard_size,guard_exact]
  unfold gauge
  have z : 2*(23+(11*(6*n+252)+17+64)*(11*(6*n+252)+17)) +
      2*((n+42)*2)+0 + (124*n^2+15148*n+423516) = (94*(n+43))^2 := by ring
  exact (Nat.le_add_right ..).trans_eq z

theorem block_size (n : ℕ) : (384*(n+42))^2 ≤ 2^((n+42)*2) := by
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  have h : n < 2^n := Nat.lt_two_pow_self
  rw [Nat.pow_add]
  omega

theorem lead {n : ℕ} {t : List SimpleCode} (w : Plain (initial (guard n) 154 (n+1)) t)
    (e : ∀ z ∈ t, ¬ (marker n).Top z.val.2) :
    ∃ p, Plain ((94*(n+43))^2) p ∧ t.length ≤ p.length := by
  obtain ⟨l,b,c⟩ := block (marker_simple n) (marker_full n) (outlay n)
  rw [Nat.mul_one] at c
  have h := (Native.quadratic n).trans ((block_size n).trans c)
  refine ⟨l++t,b.good.append w (h.trans (Nat.le_add_left ..)) ?_,by simp⟩
  intro z hz y hy a
  obtain ⟨i,j,rfl,_⟩ := b.form z hz
  exact e _ hy ((core _ i j).trans a)

theorem first_schedule {n : ℕ} {l : List Code}
    (v : ∀ y ∈ l, ¬subcubic (guard n) y) (w : ∀ y ∈ l, ¬(marker n).Top y.2)
    (q : l.Pairwise fun x y => ¬subcubic x y) (r : Quota charge (n+1) l) :
    ∃ t, Plain ((94*(n+43))^2) t ∧ n+1+l.length ≤ t.length := by
  obtain ⟨u,b,m,d⟩ := service (h := 154)
    (fun i => (Explicit.charge_elem.bound i).trans (tower.step 153 _).le) q r
  have p := b.mono (j := allowance (guard n) 154 154 (n+1)) (Nat.le_add_left ..)
  obtain ⟨t,k,_,_,z,h⟩ := boost_marks (d := 154) (j := 0) (Nat.zero_add _) p (protect_zero m v)
  have f : ∀ y ∈ t, ¬(marker n).Top y.val.2 := by
    intro y a j
    rcases h y a with g|⟨c,u',v',rfl⟩
    · obtain ⟨x,u',i',j',rfl⟩ := m _ g
      exact w x u' (strip_pack (marker_full n) j)
    exact different n (strip_pack (marker_full n) j)
  obtain ⟨l',a,c⟩ := lead k f
  exact ⟨l',a,(Nat.add_le_add_left d (n+1)).trans ((z (by decide)).trans c)⟩

theorem certificate (n : ℕ) :
    ∃ t, Hardy.Plain ((94*(n+43))^2) t ∧ endpoint n < t.length := by
  obtain ⟨B,fit⟩ := builder n
  let u : Trees := ⟨first n,first_rooted n⟩
  have e : u.val ≤ first n := le_rfl
  let x : Slice n := ⟨⟨job n u,job_normal e⟩,job_ceiling e⟩
  have q : x.val.val.count ≤ pace (n+1) := by
    change (job n u).count ≤ _
    rw [job_count,show u.val.count = 3*n+12 from first_count n]
    exact first_pace n
  have pen : Pending n x.val.val (fast u) := .add u e .done
  obtain ⟨t,a,_,c,d⟩ := landing_fast fit x (Nat.le_succ _) (Nat.le_succ n) q pen
  have ex : ∀ y ∈ t.map B.encode, ¬subcubic (guard n) y := by
    intro y m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact B.excludes z
  have w : ∀ y ∈ t.map B.encode, ¬(marker n).Top y.2 := by
    intro y m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact separate B z
  obtain ⟨s,f,p⟩ := first_schedule ex w (falls_bad a) c
  rw [List.length_map] at p
  refine ⟨s,f,?_⟩
  change fast u n < _
  omega


#print axioms outlay
#print axioms certificate

end Start
end
end SCG.Hardy
