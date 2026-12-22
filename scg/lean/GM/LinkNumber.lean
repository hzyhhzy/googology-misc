import GM.LiftLink
import GM.InkReady
import GM.TwoCentres

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open SCG.Incidence Cubic
namespace Lift
variable {i : x.index} {σ : Spin} {L : Slot → Set (Option x.index)}
  {l : Link x.graph (some i) none σ L} {a b : x.Cable}

open Paint.Pivot Spin Ink

theorem flip_three (u : Spin) (h : ∃ k, u k = k) (d : ∃ k, u k ≠ k) :
    Flip u := by
  have val : ∀ a b c : Slot, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∨ b = 1 ∨ c = 2) → (a ≠ 0 ∨ b ≠ 1 ∨ c ≠ 2) →
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
      (a = 0 ∧ b = 2 ∧ c = 1) := by decide
  have l : u 0 = 0 ∨ u 1 = 1 ∨ u 2 = 2 := by
    obtain ⟨k,v⟩ := h
    rcases slot_cases k with rfl|rfl|rfl <;> tauto
  have m : u 0 ≠ 0 ∨ u 1 ≠ 1 ∨ u 2 ≠ 2 := by
    obtain ⟨k,v⟩ := d
    rcases slot_cases k with rfl|rfl|rfl <;> tauto
  have test (v : Spin) (b : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2) : u = v := by
    ext k : 1
    rcases slot_cases k with rfl|rfl|rfl
    · exact b.1
    · exact b.2.1
    exact b.2.2
  rcases val _ _ _ (u.injective.ne (by decide)) (u.injective.ne (by decide))
    (u.injective.ne (by decide)) l m with g|g|g
  · exact Or.inl (test _ g)
  · exact Or.inr (Or.inl (test _ g))
  exact Or.inr (Or.inr (test _ g))

theorem can (h : both x.graph (some i) none) : changeable x i := by
  obtain ⟨σ,τ,b,c,⟨a,e⟩,⟨k,d⟩⟩ := h
  let u := τ.symm.trans σ
  have f : Flip u := flip_three u ⟨τ a,by simp [u,e]⟩ ⟨τ k,by simpa [u] using d⟩
  refine ⟨leg x i σ,fits b,u,f,?_⟩
  have p : u.trans σ.symm = τ.symm := by ext z : 1; simp [u]
  have eq : spin u (leg x i σ) = leg x i τ := by rw [leg,spin_mul,p];rfl
  exact (congrArg (allows x (i := i)) eq).mpr (fits c)

theorem count (x : LargeCore p) :
    (rigid x).ncard ≤ (Cubic.fixed x.graph none).ncard :=
  Set.ncard_le_ncard_of_injOn some
    (fun i h => ⟨Option.some_ne_none _,fun z => h (can z)⟩)
    (fun _ _ _ _ e => Option.some.inj e)

#print axioms can

end Lift

end
end SCG.GMT
