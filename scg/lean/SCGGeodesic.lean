import SCGContract

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W}
  {s : Set V} {x y z : V} {n m : ℕ} {p q r : Dart V}

/-- Walk of prescribed length, confined to the branch set. -/
inductive Steps (G : Graph V) (s : Set V) : V → V → ℕ → Prop
  | refl {x : V} : x ∈ s → Steps G s x x 0
  | step {x y z : V} {n : ℕ} : x ∈ s → G.Adj x y → Steps G s y z n → Steps G s x z (n+1)

namespace Steps

theorem start (h : Steps G s x y n) : x ∈ s := by cases h <;> assumption

theorem stop (h : Steps G s x y n) : y ∈ s := by induction h <;> assumption

theorem trans (h : Steps G s x y n) (k : Steps G s y z m) : Steps G s x z (n + m) := by
  induction h with
  | refl => simpa using k
  | step a b _ ih =>
    rw [Nat.succ_add]
    exact .step a b (ih k)

theorem symm (h : Steps G s x y n) : Steps G s y x n := by
  induction h with
  | refl a => exact .refl a
  | step a b e ih => exact ih.trans (.step e.start b.symm (.refl a))

theorem exists_of_joined (j : Joined G.Adj s) (a : x ∈ s) (b : y ∈ s) :
    ∃ n, Steps G s x y n := by
  refine j.go (fun y => ∃ n, Steps G s x y n) ?_ x a ⟨0,.refl a⟩ y b
  rintro u hu v hv e ⟨n,h⟩
  exact ⟨n+1,h.trans (.step hu e (.refl hv))⟩

end Steps

def lengthIn (G : Graph V) (s : Set V) (x y : V) :=
  if h : ∃ n, Steps G s x y n then Nat.find h else 0

theorem Steps.le (h : Steps G s x y n) : G.lengthIn s x y ≤ n := by
  rw [lengthIn,dif_pos (show ∃ n, Steps G s x y n from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem shortest (j : Joined G.Adj s) (a : x ∈ s) (b : y ∈ s) :
    Steps G s x y (G.lengthIn s x y) := by
  have e := Steps.exists_of_joined j a b
  rw [lengthIn,dif_pos e]
  exact Nat.find_spec e

/-- Shortest path to a port, with the port itself as the last dart. -/
structure Leg (G : Graph V) (s : Set V) (x : V) (p : Dart V) where
  edge : ℕ → Dart V
  head : (edge 0).1 = x
  last : edge (G.lengthIn s x p.1) = p
  stay : ∀ i, i ≤ G.lengthIn s x p.1 → (edge i).1 ∈ s
  chain : ∀ i, i < G.lengthIn s x p.1 → (G.mate (edge i)).1 = (edge (i+1)).1

theorem Steps.record (h : Steps G s x y n) (p : Dart V) (e : p.1 = y) :
    ∃ f : ℕ → Dart V, (f 0).1 = x ∧ f n = p ∧ (∀ i ≤ n, (f i).1 ∈ s) ∧
      ∀ i < n, (G.mate (f i)).1 = (f (i+1)).1 := by
  induction h with
  | refl a =>
    exact ⟨fun _ => p,e,rfl,fun _ _ => e.symm ▸ a, by simp⟩
  | @step x y z n a b _ ih =>
    obtain ⟨g,h,l,u,d⟩ := ih e
    obtain ⟨j,hj⟩ := b
    refine ⟨(fun | 0 => (x,j) | i+1 => g i),rfl,l,?_,?_⟩
    · rintro (_|i) hi
      · exact a
      exact u i (Nat.le_of_succ_le_succ hi)
    rintro (_|i) hi
    · exact hj.trans h.symm
    exact d i (Nat.lt_of_succ_lt_succ hi)

theorem leg_exists (j : Joined G.Adj s) (a : x ∈ s) (b : p.1 ∈ s) :
    Nonempty (Leg G s x p) := by
  obtain ⟨f,h,l,u,d⟩ := (shortest j a b).record p rfl
  exact ⟨⟨f,h,l,u,d⟩⟩

end
end SCG.Graph
