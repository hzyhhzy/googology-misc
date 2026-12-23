import FreeVia
/-!
Delayed comparisons. All rows above the first use ordinary ancestor
paths. For a low edge one may wait until a higher control reaches it.
-/
namespace BM.Table.Free.Deferred
set_option autoImplicit false
variable {h x y z i j r : Nat} {A B C : Table h} {f : Nat → Nat}

def Can (A B : Table h) (f : Nat → Nat) (i j : Nat) : Prop :=
  Via A j i ∧ Reach B (f j) (f i) (f (A.p i 1))

structure Maps (A B : Table h) (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  bound : f A.n ≤ B.n
  mono : ∀ {i j}, i < j → j ≤ A.n → f i < f j
  high : ∀ {i}, i ≤ A.n → ∀ {r}, 1 < r → Chain B r (f i) (f (A.p i r))
  low : ∀ {i}, i ≤ A.n → ∃ j, j ≤ A.n ∧ Can A B f i j

def Ready (A B : Table h) (f : Nat → Nat) : Prop :=
  ∀ {i}, i < A.n → ∃ j, j < A.n ∧ Can A B f i j

namespace Maps

theorem weak (a : Maps A B f) (b : i ≤ j) (c : j ≤ A.n) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le b with rfl|lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (a.mono lt c)

theorem pos (a : Maps A B f) (b : 0 < i) (c : i ≤ A.n) : 0 < f i :=
  a.zero ▸ a.mono b c

theorem size (a : Maps A B f) (b : i ≤ A.n) : f i ≤ B.n :=
  Nat.le_trans (a.weak b (Nat.le_refl _)) a.bound

theorem before (a : Maps A B f) (b : i < A.n) : f i < B.n :=
  Nat.lt_of_lt_of_le (a.mono b (Nat.le_refl _)) a.bound

theorem next (a : Maps A B f) (b : i ≤ A.n) (c : 1 < r) :
    Chain B r (B.p (f i) r) (f (A.p i r)) := by
  by_cases hz : i = 0
  · rw [hz,A.zero,a.zero]; exact .zero _ _ _
  exact (a.high b c).next (Nat.ne_of_gt (a.mono (A.lt (by omega) _) b))

theorem path (a : Maps A B f) (b : x ≤ A.n) (c : Chain A r x y) (d : 1 < r) :
    Chain B r (f x) (f y) :=
  c.map _ fun _ _ le => a.high (Nat.le_trans le b) d

theorem reach (a : Maps A B f) (hi : i ≤ A.n) :
    Reach B (f A.n) (f i) (f (A.p i 1)) := by
  obtain ⟨j,hj,_,e⟩ := a.low hi
  exact e.weak (a.weak hj (Nat.le_refl _))

theorem route (a : Maps A B f) (le : x ≤ A.n) (c : Chain A 1 x y) :
    Reach B (f A.n) (f x) (f y) := by
  induction c with
  | refl => exact .refl _
  | step _ ih => exact (a.reach le).trans (ih (Nat.le_trans (A.le _ _) le))

theorem end_low (a : Maps A B f) (he : f A.n = B.n) (hn : 0 < A.n) :
    Reach B (B.n-1) (B.p B.n 1) (f (A.p A.n 1)) := by
  have b := a.reach (Nat.le_refl _)
  have c := a.mono (A.lt hn 1) (Nat.le_refl _)
  rw [he] at b c
  exact b.before (Nat.ne_of_gt c)

theorem root_pos (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n) :
    f A.root ≤ B.p B.n A.top := by
  rw [hl.root_eq]
  by_cases t : 1 < A.top
  · rw [← he]; exact (a.next (Nat.le_refl _) t).le
  rw [show A.top = 1 from Nat.le_antisymm (Nat.le_of_not_gt t) hl]
  exact (a.end_low he hl.npos).le

theorem top_le (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n) :
    A.top ≤ B.top := by
  have p := a.pos hl.pos (Nat.le_of_lt hl.lt)
  have c := a.root_pos hl he
  by_cases t : B.top < A.top
  · rw [top_zero t] at c; omega
  omega

theorem live (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n) : B.Live :=
  Nat.lt_of_lt_of_le hl (a.top_le hl he)

theorem back_low (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (hu : f A.root = B.root) (hm : A.Marked) :
    Reach B B.n (B.p B.n 1) B.root := by
  have c := a.route (A.le _ _) (hl.root_chain hm (show 1 ≤ A.top from hl))
  rw [he,hu] at c
  exact ((a.end_low he hl.npos).weak (Nat.sub_le _ 1)).trans c

theorem back_high (a : Maps A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked)
    (hr : 1 < r) (lt : r < B.top) : Chain B r (B.p B.n r) B.root := by
  have c := a.next (Nat.le_refl _) hr
  rw [he] at c
  rw [← hu]
  exact c.trans (a.path (A.le _ _) (hl.root_chain hm (by omega)) hr)

theorem ready_low (a : Maps A B f) (h : A.top ≤ 1) : Ready A B f := by
  intro i hi
  obtain ⟨j,hj,e⟩ := a.low (Nat.le_of_lt hi)
  rcases Nat.eq_or_lt_of_le hj with rfl|l
  · have := (e.1.last hi).1; omega
  exact ⟨j,l,e⟩

theorem cut (a : Maps A B f) (b : Pre C B) (hn : f A.n ≤ C.n) : Maps A C f := by
  refine ⟨a.zero,hn,a.mono,?_,?_⟩
  · intro i hi r hr
    exact (a.high hi hr).cut b (Nat.le_trans (a.weak hi (Nat.le_refl _)) hn)
  intro i hi
  obtain ⟨j,hj,v,e⟩ := a.low hi
  refine ⟨j,hj,v,e.same ?_⟩
  intro w le
  exact b.eq (Nat.le_trans le (Nat.le_trans (a.weak hj (Nat.le_refl _)) hn)) _

theorem drop (a : Maps A B f) (d : Ready A B f) (hn : 0 < A.n) :
    Maps A.drop B.drop f := by
  have lt : f (A.n-1) < B.n := a.before (by omega)
  have b : f A.drop.n ≤ B.drop.n := by rw [drop_n,drop_n]; omega
  apply Maps.cut _ (B.take_pre _) b
  refine ⟨a.zero,by rw [drop_n]; omega,?_,?_,?_⟩
  · intro i j hij hj
    rw [drop_n] at hj
    exact a.mono hij (by omega)
  · intro i hi r hr
    rw [drop_n] at hi
    rw [drop_p (by omega : i < A.n)]
    exact a.high (by omega) hr
  intro i hi
  rw [drop_n] at hi ⊢
  obtain ⟨j,hj,v,e⟩ := d (by omega : i < A.n)
  refine ⟨j,by omega,v.same (fun x _ h => drop_p (by omega : x < A.n)),?_⟩
  rw [drop_p (by omega : i < A.n)]
  exact e

end Maps
end BM.Table.Free.Deferred
