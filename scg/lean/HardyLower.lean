import HardyMachine
import HardySize
import HardySchedule

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open F
variable {n k j m : ℕ} {B : Builder n}

def pace (i : ℕ) := (3*i+12)^(i+1)
def charge (i : ℕ) := space (pace i)

theorem pace_elem : Elementary pace :=
  (((Elementary.const 3).mul Elementary.var).add (Elementary.const 12)).pow
    (Elementary.var.add (Elementary.const 1))

theorem charge_elem : Elementary charge := space_elem.comp pace_elem

theorem pace_base (j : ℕ) : 3*j+12 ≤ pace j := Nat.le_pow (Nat.succ_pos j)

theorem pace_step (j : ℕ) : pace j * (j+1) ≤ pace (j+1) := by
  unfold pace
  rw [Nat.pow_succ _ (j+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

def Falling {n : ℕ} (l : List (Slice n)) := l.Pairwise fun x y => y < x

theorem landing (fit : FitBuilder B) (x : Slice n) (p : n ≤ j)
    (q : m ≤ j) (r : x.val.val.count ≤ pace j) :
    ∃ t : List (Slice n), Falling t ∧ (∀ y ∈ t, y ≤ x) ∧
      Quota charge j (t.map B.encode) ∧ stage x.val m ≤ m+t.length := by
  induction x using (inferInstance : IsWellOrder _ (sliceLT n)).wf.induction generalizing m j with
  | h x ih =>
    by_cases z : x.val.val = nil
    · exact ⟨[],by simp [Falling],by simp,trivial,by rw [stage_floor z]; simp⟩
    let y : Slice n := ⟨go x.val z m,
      ceiling_down x.val.property (go x.val z m).property (go_lt x.val z m) x.property⟩
    have l : y < x := go_lt x.val z m
    have u : y.val.val.count ≤ pace (j+1) :=
      (step_size (picked x.val z) m).trans
        ((Nat.mul_le_mul r (Nat.succ_le_succ q)).trans (pace_step j))
    have w := tick_le x.val.val
    obtain ⟨t,a,b,c,d⟩ := ih y l (j := j+1) (m := m+tick x.val.val)
      (by omega) (by omega) u
    refine ⟨x::t,List.pairwise_cons.mpr ⟨fun v h => (b _ h).trans_lt l,a⟩,?_,?_,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      exact (b _ h).trans l.le
    · have e : n ≤ pace j := (show n ≤ 3*j+12 by omega).trans (pace_base j)
      exact ⟨Builder.encode_size fit e x r,c⟩
    rw [stage_rec,dif_neg z,List.length_cons]
    change stage y.val _ ≤ _
    omega

theorem falls_bad {t : List (Slice n)} (h : Falling t) :
    (t.map B.encode).Pairwise fun x y => ¬ subcubic x y := by
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {x y} u e => (B.reflects x y e).not_gt u) h

def beginAt (h n : ℕ) := initial (guard n) h n

theorem lower_run : ∃ h, ∀ n, ∃ t, Plain (beginAt h n) t ∧ hardy n ≤ t.length := by
  obtain ⟨h,sch⟩ := schedule _ charge_elem
  refine ⟨h,fun n => ?_⟩
  obtain ⟨B,fit⟩ := builder n
  let x : Slice n := ⟨⟨first n,first_rooted n⟩,ceiling_first n⟩
  have q : x.val.val.count ≤ pace n := (first_count n).trans_le (pace_base n)
  obtain ⟨t,a,_,c,d⟩ := landing fit x le_rfl le_rfl q
  have e : ∀ y ∈ t.map B.encode, ¬subcubic (guard n) y := by
    intro y m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact B.excludes z
  obtain ⟨s,f,p⟩ := sch n _ _ e (falls_bad a) c
  exact ⟨s,f,d.trans (by rw [List.length_map] at p; exact p)⟩

#print axioms landing
#print axioms lower_run

end
end SCG.Hardy
