import FreeMarkedSource
import BMForest
/-!
A canonical marked lower bound. The ancestor forest of row r is the
intersection of the first r ancestor forests, also for unused slots.
-/
namespace BM.Table.Free
set_option autoImplicit false
variable {h i j r s x y : Nat} {P Q : Table h} {f : Nat → Nat}

def Shared (P : Table h) (r x y : Nat) : Prop :=
  ∀ s ∈ List.range (r+1), Chain P s x y

instance : Decidable (Shared P r x y) := by unfold Shared; infer_instance

theorem Shared.atRow (c : Shared P r x y) (le : s ≤ r) : Chain P s x y :=
  c _ (List.mem_range.mpr (by omega))

theorem shared_zero (P : Table h) (r i : Nat) : Shared P r i 0 :=
  fun _ _ => Chain.zero _ _ _

def commonParent (P : Table h) (i r : Nat) : Nat :=
  lastHit (fun y => decide (Shared P r i y)) (i-1)

theorem common_le (P : Table h) (i r : Nat) : commonParent P i r ≤ i-1 :=
  lastHit.le _ _

theorem common_shared (P : Table h) (i r : Nat) : Shared P r i (commonParent P i r) := by
  by_cases hi : 0 < commonParent P i r
  · exact of_decide_eq_true (lastHit.hit hi)
  rw [show commonParent P i r = 0 by omega]
  exact shared_zero _ _ _

theorem common_max (c : Shared P r i j) (lt : j < i) : j ≤ commonParent P i r := by
  by_cases z : j = 0
  · omega
  exact lastHit.maximal (by omega) (by omega : j ≤ i-1) (decide_eq_true c)

def floor (P : Table h) : Table h where
  n := P.n
  p := commonParent P
  base i := by
    apply Nat.le_antisymm (common_le _ _ _)
    by_cases z : i = 0
    · omega
    apply common_max _ (by omega)
    intro s hs
    simp only [List.mem_range] at hs
    rw [show s = 0 by omega]
    exact .base _ (by omega)
  bound := by
    intro i r pr pos
    have v := common_le P i r
    have lt : commonParent P i r < i := by omega
    have c := (common_shared P i r).atRow (Nat.le_refl _)
    have f := (c.next (by omega)).le
    have b := P.bound (i:=i) pr (by omega)
    exact ⟨b.1,b.2.1,lt⟩

theorem floor_chain : Chain (floor P) r i j ↔ Shared P r i j := by
  constructor
  · intro c
    induction c with
    | refl => exact fun _ _ => .refl _
    | @step i j d ih =>
      intro s hs
      exact (common_shared P i r s hs).trans (ih s hs)
  intro c
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i = j
    · subst j;exact .refl _
    have l := (c.atRow (Nat.le_refl _)).le
    apply Chain.step
    apply ih _ ((floor P).lt (by omega) r)
    intro s hs
    exact (c _ hs).squeeze (common_shared P i r s hs) (common_max c (by omega))

theorem floor_marked (P : Table h) : (floor P).Marked := by
  intro i _ r
  by_cases z : i = 0
  · rw [z,Table.zero,Table.zero];exact .refl _
  have v : Chain (floor P) r i ((floor P).p i (r+1)) := by
    apply floor_chain.mpr
    intro s hs
    exact (common_shared P i (r+1)).atRow (by simp only [List.mem_range] at hs;omega)
  exact v.next (Nat.ne_of_gt ((floor P).lt (by omega) _))

theorem floor_emb (P : Table h) : Emb (floor P) P id := by
  refine ⟨rfl,Nat.le_refl _,fun a _ => a,?_⟩
  intro i _ r _
  exact (common_shared P i r).atRow (Nat.le_refl _)

theorem floor_greatest (e : Emb Q P f) (mq : Q.Marked) : Emb Q (floor P) f := by
  refine ⟨e.zero,e.bound,e.mono,?_⟩
  intro i hi r _
  apply floor_chain.mpr
  intro s hs
  simp only [List.mem_range] at hs
  exact e.path hi (mq.mono hi (.one _ _ _) (by omega : s ≤ r))

theorem floor_rank [Rank h] (P : Table h) : floor P ≼ʳ P :=
  MarkedSource.rank (floor_emb P) (floor_marked P)

theorem floor_best [Rank h] (e : Emb Q P f) (mq : Q.Marked) : Q ≼ʳ floor P :=
  (floor_greatest e mq).rank (floor_marked _)

end BM.Table.Free

#print axioms BM.Table.Free.floor_rank
#print axioms BM.Table.Free.floor_best
