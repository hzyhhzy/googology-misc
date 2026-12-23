import FreeDemote
/-! A decidable finite witness for simultaneous demotion. R and C can
be any two lists of pairs, and need not be maximal. -/
namespace BM.Table.Free.Demotion
set_option autoImplicit false
variable {r u w a b i j k s t x y d e : Nat}
variable {P Q : Table (r+1)}
variable {R C : Nat → Nat → Prop}

abbrev Pairs := List (Nat × Nat)
variable {L D : Pairs}

def rel (L : Pairs) (a b : Nat) : Prop := (a,b) ∈ L

instance : Decidable (Cell (rel L) (rel D) a b x y) := by
  unfold Cell rel
  infer_instance

def checkSafe (Q : Table (r+1)) (L : Pairs) : Prop :=
  ∀ t ∈ L, t.1 ≤ t.2 ∧ (t.1 < t.2 →
    (t.2 ≤ Q.n → (t.1,Q.p t.2 r) ∈ L) ∧
    ∀ i ∈ List.range (Q.n+1), Q.p i (r+1) = t.2 → (t.1,i) ∈ L)

def checkCarry (P Q : Table (r+1)) (L D : Pairs) : Prop :=
  ∀ t ∈ D, t ∈ L ∧ t.1 < t.2 ∧
    (t.2 ≤ P.n → P.p t.2 (r+1) ≠ Q.p t.2 (r+1) → (t.1,P.p t.2 (r+1)) ∈ D)

def test (P Q : Table (r+1)) (L D : Pairs) : Prop :=
  0 < r ∧ P.n = Q.n ∧ checkSafe Q L ∧ checkCarry P Q L D ∧
  ∀ i ∈ List.range (P.n+1),
    P.p (Q.p i (r+1)) (r+1) = Q.p (Q.p i (r+1)) (r+1) ∧
    (∀ s ∈ List.range r, 0 < s → P.p i s = Q.p i s) ∧
    Cell (rel L) (rel D) (P.p i r) (P.p i (r+1)) (Q.p i r) (Q.p i (r+1))

instance : Decidable (checkSafe Q L) := by unfold checkSafe; infer_instance
instance : Decidable (checkCarry P Q L D) := by unfold checkCarry; infer_instance
set_option synthInstance.maxSize 2000 in
instance : Decidable (test P Q L D) := by unfold test; infer_instance

theorem test.cert (z : test P Q L D) : Cert P Q (rel L) (rel D) := by
  obtain ⟨h,n,m,c,v⟩ := z
  unfold checkSafe at m
  simp only [List.mem_range] at v m
  refine ⟨h,n,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact fun e => (m _ e).1
  · exact fun e lt bq => ((m _ e).2 lt).1 bq
  · intro a i hi e lt
    exact ((m _ e).2 lt).2 i (by omega) rfl
  · exact fun e => ⟨(c _ e).1,(c _ e).2.1⟩
  · exact fun e => (c _ e).2.2
  · exact fun hi => (v _ (Nat.lt_succ_of_le hi)).1
  · exact fun hi s hs sr => (v _ (Nat.lt_succ_of_le hi)).2.1 s sr hs
  exact fun hi => (v _ (Nat.lt_succ_of_le hi)).2.2

theorem test.rank [Rank (r+1)] (z : test P Q L D) : P ≼ʳ Q :=
  z.cert.rank

end BM.Table.Free.Demotion
