import FreeReturnRank
/-! A finite implementation of the block comparison predicate. -/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

instance : Decidable (Head f i) := by unfold Head; infer_instance
instance : Decidable (Edge A B f D i r) := by unfold Edge; infer_instance

def record (A B : Table h) (f D : Nat → Nat) (i a t : Nat) : Prop :=
  Head f a ∧ f a = f i ∧ 0 < D a ∧ 0 < t ∧ t + (i-a) < f a ∧
  ∀ r ∈ List.range (h+1),
    (D a ≤ r → A.p a r = 0) ∧
    (0 < r → 0 < A.p i r →
      a ≤ A.p i r ∧ B.p (t+(i-a)) r = t+(A.p i r-a))

set_option synthInstance.maxSize 2048 in
instance : Decidable (record A B f D i a t) := by unfold record;infer_instance

theorem body_iff : (∃ a t, Body A B f D i a t) ↔
    ∃ a ∈ List.range i, record A B f D i a (B.p (f a) (D a)) := by
  constructor
  · rintro ⟨a,t,w⟩
    refine ⟨a,List.mem_range.mpr w.lt,?_⟩
    rw [w.call]
    exact ⟨w.first,w.same,w.level,w.pos,w.before,fun r _ => ⟨w.flat r,w.link r⟩⟩
  rintro ⟨a,hi,v,b,dp,p,z,d⟩
  simp only [List.mem_range,Nat.lt_succ_iff] at d hi
  refine ⟨a,_,v,hi,b,dp,?_,rfl,p,z,?_⟩
  · intro r hr
    rcases Nat.lt_or_ge h r with gt|le
    · exact A.above gt _
    exact (d r le).1 hr
  intro r hr u
  exact (d r (A.bound hr (Nat.ne_of_gt u)).2.1).2 hr u

def accept (A B : Table h) (f D : Nat → Nat) : Prop :=
  f 0 = 0 ∧ f A.n ≤ B.n ∧
  ∀ i ∈ List.range (A.n+1),
    (∀ j ∈ List.range (i+1), f j ≤ f i) ∧
    (Head f i → ∀ r ∈ List.range (h+1), 0 < r → 0 < A.p i r → Edge A B f D i r) ∧
    (0 < i → ¬ Head f i → ∃ a ∈ List.range i, record A B f D i a (B.p (f a) (D a)))

set_option synthInstance.maxSize 4096 in
instance : Decidable (accept A B f D) := by unfold accept; infer_instance

theorem accept_iff : accept A B f D ↔ Maps A B f D := by
  simp only [accept,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨z,b,d⟩
    refine ⟨z,b,fun le h => (d _ h).1 _ le,?_,?_⟩
    · intro i hi v r hr u
      exact (d _ hi).2.1 v r (A.bound hr (Nat.ne_of_gt u)).2.1 hr u
    intro i pi hi v
    apply body_iff.mpr
    simp only [List.mem_range]
    exact (d i hi).2.2 pi v
  intro m
  refine ⟨m.zero,m.bound,?_⟩
  intro i hi
  refine ⟨fun _ a => m.mono a hi,fun v r _ => m.edge hi v r,?_⟩
  intro pi v
  have q := body_iff.mp (m.body pi hi v)
  simp only [List.mem_range] at q
  exact q

theorem accept.rank [Rank h] (w : accept A B f D) : A ≼ʳ B :=
  (accept_iff.mp w).rank

end BM.Table.Free.Return
#print axioms BM.Table.Free.Return.accept.rank
