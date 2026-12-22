import SCGSquares

namespace SCG.Graph
noncomputable section
namespace Drum

variable {n r k : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n} {b : Bool}

/-- The first r columns form the only interval of consecutive squares. -/
structure Stripe (σ : Equiv.Perm (Fin n)) (r : ℕ) : Prop where
  length : 2 ≤ r
  room : r+2 ≤ n
  size : 5 ≤ n
  fix : ∀ i : Fin n, i.val < r → σ i = i
  outside : ∀ i j : Fin n, r ≤ i.val → Near i j → ¬ Near (σ i) (σ j)

namespace Stripe
variable (h : Stripe σ r)
include h

theorem fix' (b : Bool) (l : i.val < r) : xport σ b i = i := by
  cases b
  · exact h.fix _ l
  · exact σ.symm_apply_eq.mpr (h.fix _ l).symm

theorem inside (l : (σ i).val < r) : i.val < r := by
  rwa [σ.injective (h.fix _ l)] at l

theorem the_square (i : Fin n) (b : Bool) :
    (graph σ).Square (i,b) ↔ i.val < r := by
  rw [square h.size]
  constructor
  · rintro ⟨j,g,u⟩
    cases b with
    | false =>
      exact lt_of_not_ge fun k => h.outside i j k g u
    | true =>
      have l : (σ.symm i).val < r := lt_of_not_ge (fun k =>
        h.outside (σ.symm i) (σ.symm j) k u (by simpa using g))
      have e : σ.symm i = i := (h.fix _ l).symm.trans (σ.apply_symm_apply _)
      exact e ▸ l
  intro v
  obtain ⟨j,g,l⟩ : ∃ j, Near i j ∧ j.val < r := by
    by_cases e : i.val = 0
    · exact ⟨next i,.inl rfl,by
        have := h.length
        have := h.room
        simp [next,e,show 1 < n by omega]
        omega⟩
    exact ⟨prev i,.inr rfl,by simp [prev,e]; omega⟩
  exact ⟨_,g,by rw [h.fix' b v,h.fix' b l]; exact g⟩

theorem depth (k : ℕ) (i : Fin n) (b : Bool) :
    (graph σ).Depth k (i,b) ↔ k ≤ i.val ∧ i.val + k < r := by
  have len := h.length
  have room := h.room
  induction k generalizing i b with
  | zero => simpa only [Depth,Nat.zero_le,true_and,Nat.add_zero] using h.the_square i b
  | succ k ih =>
    rw [Depth]
    constructor
    · rintro ⟨w,m⟩
      obtain ⟨p,u⟩ := (ih i b).mp w
      have l := (ih (prev i) b).mp (m _ ((adj_same ..).mpr (Or.inr rfl)))
      have v := (ih (next i) b).mp (m _ ((adj_same ..).mpr (Or.inl rfl)))
      simp only [prev] at l
      simp only [next] at v
      split_ifs at l v <;> omega
    · rintro ⟨l,m⟩
      refine ⟨(ih i b).mpr (by omega),?_⟩
      rintro ⟨j,c⟩ w
      apply (ih _ _).mpr
      rcases (adj ..).mp w with ⟨g,rfl⟩|⟨e,rfl⟩
      · rw [near_eq] at g
        omega
      rw [← e,h.fix' b (by omega)]
      omega

theorem max_depth (k : ℕ) : (∃ v, (graph σ).Depth k v) ↔ 2*k < r := by
  constructor
  · rintro ⟨⟨i,b⟩,u⟩
    have := (h.depth _ _ _).mp u
    omega
  intro z
  have := h.room
  exact ⟨(⟨k,by omega⟩,false),(h.depth ..).mpr (by simp; omega)⟩

theorem depth_pin (l : i.val + i.val < r) (k : ℕ) (b : Bool) :
    (graph σ).Depth k (i,b) ↔ k ≤ i.val := by
  rw [h.depth]
  omega

end Stripe

theorem stripe_length {r s : ℕ} (u : Stripe σ (2*r+1))
    {τ : Equiv.Perm (Fin n)} (v : Stripe τ (2*s+1)) (top : (graph σ).Top (graph τ)) :
    r = s := by
  obtain ⟨f,⟨a⟩⟩ := top
  have sur := Finite.surjective_of_injective a.inj
  have bound (k : ℕ) : 2*k < 2*s+1 ↔ 2*k < 2*r+1 := by
    rw [← v.max_depth,← u.max_depth]
    have e := a.depth sur (full σ (by have := u.size; omega)) k
    constructor
    · rintro ⟨z,l⟩
      obtain ⟨y,rfl⟩ := sur z
      exact ⟨_,(e _).mp l⟩
    rintro ⟨z,l⟩
    exact ⟨_,(e _).mpr l⟩
  have h := bound r
  have g := bound s
  omega

theorem pin_eq {τ : Equiv.Perm (Fin n)} {f : Pt n → Pt n} {c : Bool}
    (u : Stripe σ r) (v : Stripe τ r) (a : Routing (graph σ) (graph τ) f)
    (li : i.val + i.val < r) (lj : j.val + j.val < r) (e : f (i,b) = (j,c)) : i = j := by
  have h (k : ℕ) : k ≤ j.val ↔ k ≤ i.val := by
    rw [← u.depth_pin li k b,← v.depth_pin lj k c,← e]
    exact a.depth (Finite.surjective_of_injective a.inj) (full σ (by have := u.size; omega)) _ _
  exact Fin.ext (Nat.le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

#print axioms stripe_length
#print axioms pin_eq
end Drum
end
end SCG.Graph
