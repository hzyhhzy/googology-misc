import SCGPanelDisc

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
namespace Panel
variable {T : Type} [Size n] {P : Panel n T} {a : Site n ⊕ T → V} {b : Bool} {x : T}
def project (i : Fin n) := min i.val (n-1-i.val)

omit [Size n] in
theorem project_left {i : Fin n} (h : 2*i.val < n) : project i = i.val := by
  unfold project; omega

def gap (i j : ℕ) := i-j + (j-i)

theorem gap_symm (i j : ℕ) : gap i j = gap j i := by unfold gap; omega
theorem triangle (i j k : ℕ) : gap i k ≤ gap i j + gap j k := by unfold gap; omega
@[simp] theorem gap_self (i : ℕ) : gap i i = 0 := by unfold gap; omega

omit [Size n] in
theorem close_of_consecutive {i j : Fin n} (h : Consecutive i.val j.val) :
    gap (project i) (project j) ≤ 1 := by unfold Consecutive at h; unfold gap project; omega

omit [Size n] in
theorem next_close (i : Fin n) : gap (project i) (project (next i)) ≤ 1 := by
  by_cases e : i.val+1 < n
  · apply close_of_consecutive
    exact Or.inl (by simp [next,e])
  have z : (next i).val = 0 := by simp [next,e]
  unfold gap project
  omega

omit [Size n] in
theorem prev_close (i : Fin n) : gap (project i) (project (prev i)) ≤ 1 := by
  rw [gap_symm]
  simpa using next_close (prev i)

def index (P : Panel n T) : Site n ⊕ T → Fin n
  | .inl p => p.1.2
  | .inr x => P.pos x

def dist (P : Panel n T) (x y : Site n ⊕ T) := gap (project (P.index x)) (project (P.index y))

omit [Size n] in
@[simp] theorem dist_self (P : Panel n T) (x) : P.dist x x = 0 := gap_self _

theorem cell_close (p : Site n) :
    gap (project p.1.2) (project ((quad n).other p).1.2) ≤ 1 := by
  obtain ⟨⟨i,j⟩,k⟩ := p
  rcases cases4 k with rfl|rfl|rfl|rfl
  · by_cases h : i = first n
    · subst i; rw [cap,gap_symm]; exact close_of_consecutive (twin_adj _)
    rw [north i j h]; simp
  · exact next_close _
  · by_cases h : i = last n
    · subst i; rw [floor,gap_symm]; exact close_of_consecutive (twin_adj _)
    rw [south i j h]; simp
  exact prev_close _

theorem foot_close (P : Panel n T) (x : T) (b : Bool) :
    P.dist (.inr x) (.inl (P.foot x b)) ≤ 1 := by
  cases b
  · exact (gap_self (project (P.pos x))).le.trans (Nat.zero_le _)
  rw [dist,gap_symm]
  exact close_of_consecutive (twin_adj _)

theorem step (P : Panel n T) (p : Dart P.seat.Pt) :
    P.dist p.1 (P.graph.mate p).1 ≤ 1 := by
  change P.dist p.1 (P.seat.mate p).1 ≤ 1
  rcases P.seat.cases_dart p with ⟨q,h,rfl⟩|⟨x,b,rfl⟩|⟨x,b,rfl⟩|⟨x,rfl⟩
  · rw [Seat.normal h]
    obtain ⟨⟨i,j⟩,k⟩ := q
    rcases slot_cases k with rfl|rfl|rfl
    · exact (gap_self (project i.2)).le.trans (Nat.zero_le _)
    · exact (gap_self (project i.2)).le.trans (Nat.zero_le _)
    exact cell_close _
  · rw [Seat.special,dist,gap_symm]
    exact P.foot_close _ _
  · rw [Seat.entry]
    exact P.foot_close _ _
  simp

theorem shells {k : ℕ} (P : Panel n T)
    (sep : ∀ x y, gap (project (P.pos x)) (project (P.pos y)) ≤ 4*k → x = y) :
    P.graph.Shells k P.dist := by
  refine ⟨P.dist_self,?_,?_⟩
  · intro x p _
    exact (triangle _ (project (P.index p.1)) _).trans (Nat.add_le_add_left (P.step p) _)
  intro x p hp q hq
  obtain ⟨i,rfl⟩ := (P.seat.used p).mp hp.2
  obtain ⟨j,rfl⟩ := (P.seat.used q).mp hq.2
  have l : gap (project (P.index x)) (project (P.pos i)) ≤ 2*k := hp.1
  have t : gap (project (P.index x)) (project (P.pos j)) ≤ 2*k := hq.1
  rw [gap_symm] at l
  have e := sep i j ((triangle _ (project (P.index x)) _).trans (by omega))
  rw [e]

#print axioms shells

end Panel

end Cylinder

end
end SCG.Graph
