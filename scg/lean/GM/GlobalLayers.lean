import SCGLayers
import Mathlib.Order.WellFoundedSet

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Layers
open Set Set.PartiallyWellOrderedOn
variable {T : Layers A} {r K : ℕ} {Z : Set A}

/-- The boundary condition only mentions paths passing through this or a higher level. -/
def region (T : Layers A) (r : ℕ) (Z : Set A) : Set A :=
  {x | r ≤ T.level x ∧ ∀ y, T.Path r x y → T.level y < r → y ∈ Z}

def sliceAt (T : Layers A) (r : ℕ) (Z : Set A) :=
  {x | x ∈ T.region r Z ∧ T.level x = r}

/-- A simultaneous, history-independent condition on the immediate children. -/
def LocalWqo (T : Layers A) (R : A → A → Prop) :=
  ∀ (X : Set A), {y | ∃ x ∈ X, T.edge x y}.PartiallyWellOrderedOn R →
    X.PartiallyWellOrderedOn R

/-- In a minimal bad sequence the proper descendants back at the starting
level are well-quasi-ordered. No finiteness assumption on branching is needed. -/
theorem sameDescendants (g : T.gap R) {f : ℕ → A}
    (a : IsBadSeq R (T.sliceAt r Z) f) (b : ∀ n, IsMinBadSeq R T.size (T.sliceAt r Z) n f) :
    {y | ∃ n, T.Path r (f n) y ∧ T.level y = r}.PartiallyWellOrderedOn R := by
  rw [iff_forall_not_isBadSeq]
  intro u v
  choose m p e using v.1
  let k := Nat.find (show ∃ i, i ∈ Set.range m from ⟨_,0,rfl⟩)
  have low : ∀ i, k ≤ m i := fun i => Nat.find_min' _ (Set.mem_range_self i)
  obtain ⟨i,d⟩ : k ∈ Set.range m := Nat.find_spec _
  let w := fun n => if n < k then f n else u (i + (n-k))
  apply b k w (fun l h => (ite_eq_left h).symm)
  · have h := (p i).drop
    rw [d] at h
    simpa [w] using h
  refine ⟨?_,?_⟩
  · intro l
    unfold w
    split
    · exact a.1 l
    refine ⟨⟨(e _).ge,fun y q d => ?_⟩,e _⟩
    exact (a.1 _).1.2 y ((p _).trans (e _).ge q) d
  intro l n h t
  unfold w at t
  by_cases hl : l < k
  · rw [ite_eq_left hl] at t
    by_cases hn : n < k
    · rw [ite_eq_left hn] at t
      exact a.2 l n h t
    rw [ite_eq_right hn] at t
    exact a.2 l _ (hl.trans_le (low _))
      (g (by rw [(a.1 _).2]; exact p _) ((e _).trans (a.1 _).2.symm) t)
  rw [ite_eq_right hl,ite_eq_right (show ¬n < k by omega)] at t
  exact v.2 _ _ (by omega) t

theorem region_wqo (g : T.gap R) (loc : T.LocalWqo R) (bd : ∀ x, T.level x ≤ K)
    (r : ℕ) : ∀ Z : Set A, Z.PartiallyWellOrderedOn R →
        (T.region r Z).PartiallyWellOrderedOn R := by
  intro Z z
  by_cases d : r ≤ K
  · have ih := region_wqo g loc bd (r+1)
    have v : (T.sliceAt r Z).PartiallyWellOrderedOn R := by
      rw [iff_not_exists_isMinBadSeq T.size]
      rintro ⟨f,a,b⟩
      let Y := {y | ∃ n, T.Path r (f n) y ∧ T.level y = r}
      have h : (Y ∪ Z).PartiallyWellOrderedOn R := (sameDescendants (R := R) g a b).union z
      have u : (Set.range f).PartiallyWellOrderedOn R := by
        apply loc
        apply (h.union (ih _ h)).mono
        rintro y ⟨_,⟨n,rfl⟩,e⟩
        rcases lt_trichotomy (T.level y) r with l|l|l
        · exact Or.inl (Or.inr ((a.1 n).1.2 y (.one e) l))
        · exact Or.inl (Or.inl ⟨n,.one e,l⟩)
        refine Or.inr ⟨l,fun t q b => ?_⟩
        have p : T.Path r (f n) t := .more e l.le (q.mono (Nat.le_succ _))
        rcases (Nat.le_of_lt_succ b).eq_or_lt with eq|lt
        · exact Or.inl ⟨n,p,eq⟩
        exact Or.inr ((a.1 n).1.2 t p lt)
      exact (iff_forall_not_isBadSeq _ _).mp u f ⟨Set.mem_range_self,a.2⟩
    apply (v.union (ih _ (v.union z))).mono
    intro x a
    rcases a.1.eq_or_lt with e|e
    · exact Or.inl ⟨a,e.symm⟩
    refine Or.inr ⟨e,fun y q b => ?_⟩
    have p := q.mono (Nat.le_succ _)
    rcases (Nat.le_of_lt_succ b).eq_or_lt with eq|lt
    · exact Or.inl ⟨⟨eq.ge,fun w h l => a.2 w (p.trans eq.ge h) l⟩,eq⟩
    exact Or.inr (a.2 y p lt)
  exact (partiallyWellOrderedOn_empty R).mono fun x a => (d (a.1.trans (bd x))).elim
termination_by K + 1 - r

theorem global_wqo (g : T.gap R) (loc : T.LocalWqo R) (bd : ∀ x, T.level x ≤ K) :
    WellQuasiOrdered R :=
  partiallyWellOrderedOn_univ_iff.mp ((region_wqo (R := R) g loc bd 0 ∅
    (partiallyWellOrderedOn_empty R)).mono fun _ _ =>
      ⟨Nat.zero_le _,fun _ _ v => (Nat.not_lt_zero _ v).elim⟩)

#print axioms global_wqo
end Layers

end
end SCG.Upper
