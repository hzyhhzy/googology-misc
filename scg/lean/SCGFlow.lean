import SCGLocate

/-! Unit capacities on the undirected edges. Skew-symmetry includes the
zero on an unused slot. Walks in the residual network carry one unit. -/
namespace SCG.Graph
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {p q : Dart V} {x y z : V}

structure Flow (G : Graph V) where
  u : Dart V → ℤ
  flip : ∀ q, u (G.mate q) = -u q
  cap : ∀ q, u q ≤ 1

namespace Flow
variable (a : Flow G)

def div (x : V) : ℤ := ∑ i, a.u (x,i)

def zero (G : Graph V) : Flow G where
  u _ := 0
  flip _ := (neg_zero).symm
  cap _ := by decide

@[simp] theorem div_zero (G : Graph V) (x : V) : (zero G).div x = 0 := by
  simp [div,zero]

theorem lower (q : Dart V) : -1 ≤ a.u q := by
  have t := a.cap (G.mate q)
  rw [a.flip] at t
  omega

def add (q : Dart V) (lt : a.u q < 1) : Flow G where
  u r := a.u r + bit (r = q) - bit (r = G.mate q)
  flip r := by
    have g (p : Dart V) : G.mate r = p ↔ r = G.mate p :=
      ⟨fun e => by rw [← e,flip_flip], fun e => by rw [e,flip_flip]⟩
    rw [a.flip,g,g (G.mate q),flip_flip]
    omega
  cap r := by
    have l := a.cap r
    by_cases e : r = q
    · rw [bit_true e,e]
      unfold bit
      split <;> omega
    rw [bit_false e]
    unfold bit
    split <;> omega

theorem sum_at_dart (x : V) (q : Dart V) :
    ∑ i : Slot, bit ((x,i) = q) = bit (x = q.1) := by
  rw [sum_bit]
  · rcases q with ⟨v,j⟩
    simp
  exact fun _ _ h k => congrArg Prod.snd (h.trans k.symm)

theorem div_add (q : Dart V) (lt : a.u q < 1) (v : V) :
    (a.add q lt).div v = a.div v + bit (v = q.1) - bit (v = (G.mate q).1) := by
  simp only [div,add,sum_sub_distrib,sum_add_distrib,sum_at_dart]

def Reach (a : Flow G) (x : V) : ℕ → V → Prop
  | 0, v => v = x
  | n+1, v => a.Reach x n v ∨ ∃ q : Dart V, a.Reach x n q.1 ∧ a.u q < 1 ∧ (G.mate q).1 = v

theorem reach_mono {n : ℕ} (h : a.Reach x n y) : a.Reach x (n+1) y := .inl h

theorem augment {n : ℕ} (r : a.Reach x n y) :
    ∃ b : Flow G, (∀ v, b.div v = a.div v + bit (v = x) - bit (v = y)) ∧
      ∀ q, b.u q ≠ a.u q → a.Reach x n q.1 := by
  induction n generalizing y with
  | zero =>
    change y = x at r
    subst y
    exact ⟨a,fun _ => by omega,fun _ h => (h rfl).elim⟩
  | succ n ih =>
    by_cases h : a.Reach x n y
    · obtain ⟨b,k,d⟩ := ih h
      exact ⟨b,k,fun q m => a.reach_mono (d q m)⟩
    rw [Reach] at r
    obtain ⟨q,k,l,e⟩ := r.resolve_left h
    obtain ⟨b,m,d⟩ := ih k
    have eq : b.u (G.mate q) = a.u (G.mate q) := by
      by_contra ne
      exact h (e ▸ d _ ne)
    rw [b.flip,a.flip,neg_inj] at eq
    have cap : b.u q < 1 := eq.trans_lt l
    refine ⟨b.add q cap,fun v => ?_,?_⟩
    · rw [b.div_add,m,e]
      omega
    · intro p changed
      by_cases t : p = q
      · subst p
        exact a.reach_mono k
      by_cases u : p = G.mate q
      · subst p
        exact e.symm ▸ r
      apply a.reach_mono
      apply d
      simpa [add,bit,t,u] using changed

def Basin (x : V) := {v | ∃ n, a.Reach x n v}

theorem self_mem (x : V) : x ∈ a.Basin x := ⟨0,rfl⟩

theorem saturated (h : G.Out (a.Basin x) q) : a.u q = 1 := by
  apply le_antisymm (a.cap _)
  by_contra! l
  obtain ⟨n,k⟩ := h.1
  exact h.2 ⟨n+1,.inr ⟨q,k,l,rfl⟩⟩

end Flow
end
end SCG.Graph
