import FreeRowRank

/-! Decidable finite certificates for local changes of row labels. -/
namespace BM.Table.Free
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

abbrev Edge := Nat × Nat × Nat × Nat
abbrev Plan := List (List Nat)
variable {L : List Edge} {D : Plan}

def closed (L : List Edge) : Prop :=
  ∀ e ∈ L, ∀ c ∈ L,
    (e.1 = c.1 → c.2.1 < e.2.1 → c.2.2.1 < e.2.2.1 → (e.2.2.2,c.2) ∈ L) ∧
    (e.2.2.2 = c.1 → (c.2.1 < e.2.1 ↔ c.2.2.1 < e.2.2.1))

instance : Decidable (closed L) := by unfold closed; infer_instance

def rules (L : List Edge) (c : closed L) : Rules where
  edge i r s j := (i,r,s,j) ∈ L
  carry := fun e a h g => (c _ e _ a).1 rfl h g
  compare := fun e a => (c _ e _ a).2 rfl

def pass (L : List Edge) (D : Plan) (P Q : Table h) : Prop :=
  closed L ∧ P.n = Q.n ∧ ∀ i ∈ List.range (P.n+1),
  0 < i →
  (∀ r ∈ List.range (h+1), 0 < r → 0 < P.p i r →
     0 < cells D i r ∧ Q.p i (cells D i r) = P.p i r ∧
       (i,r,cells D i r,P.p i r) ∈ L ∧
       ∀ s ∈ List.range (h+1), r < s → 0 < P.p i s → cells D i r < cells D i s) ∧
  (∀ s ∈ List.range (h+1), 0 < s → 0 < Q.p i s →
     ∃ r ∈ List.range (h+1), 0 < r ∧ 0 < P.p i r ∧ cells D i r = s)

set_option synthInstance.maxSize 2000 in
instance : Decidable (pass L D P Q) := by unfold pass; infer_instance

theorem pass.related (e : pass L D P Q) : Related (rules L e.1) id P Q := by
  refine ⟨e.2.1,?_⟩
  intro i hi hn
  have u := e.2.2
  simp only [List.mem_range] at u
  obtain ⟨p,q⟩ := u i (by omega) hi
  have b : ∀ r, 0 < P.p i r → r < h+1 := by
    intro r pr
    by_cases a : h<r
    · rw [P.above a] at pr;omega
    omega
  refine ⟨cells D i,fun r hr pr => (p _ (b _ pr) hr pr).1,
    fun r hr pr => (p _ (b _ pr) hr pr).2.1,fun r hr pr => (p _ (b _ pr) hr pr).2.2.1,?_,
    fun r s hr ht pr ps => (p _ (b _ pr) hr pr).2.2.2 _ (b _ ps) ht ps⟩
  intro s hs qs
  by_cases a : h<s
  · rw [Q.above a] at qs;omega
  obtain ⟨r,_,d⟩ := q s (by omega) hs qs
  exact ⟨r,d⟩

theorem pass.rank [Rank h] (e : pass L D P Q) : P ≈ʳ Q :=
  e.related.rank

end BM.Table.Free
