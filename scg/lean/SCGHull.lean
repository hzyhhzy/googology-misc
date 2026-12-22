import SCGPsiTop

namespace SCG.Buchholz
open Ordinal
open scoped Classical Ordinal
noncomputable section
variable {a b t u x y z γ δ θ : O} {j k : ℕ} {i l : Idx} {X Y : Set O}

abbrev κo (j : ℕ) := Ω ↑j
abbrev ψ (j : ℕ) := psi ↑j

theorem below_limit (j : ℕ) : κo j < Λ :=
  (psi_zero ↑j).symm.trans_lt (psi_lt_Ω (WithTop.coe_lt_top j) 0)

theorem level_lt (h : j < k) : κo j < κo k := by
  rw [κo,← psi_zero]
  exact psi_lt_Ω (WithTop.coe_lt_coe.mpr h) 0

theorem ψ_small (j : ℕ) (x : O) : ψ j x < κo (j+1) :=
  psi_lt_Ω (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)) x

theorem C.lower (h : C θ ↑j x) (u : x < κo (j+1)) : x < ψ j θ := by
  refine C.recCases (P := fun x => x < κo (j+1) → x < ψ j θ) h ?_ ?_ ?_ u
  · exact fun _ h _ => h.trans_le (le_psi _ _)
  · intro x y _ _ f g u
    exact psi_principal _ _ (f (le_self_add.trans_lt u)) (g (le_add_self.trans_lt u))
  · intro l x g _ p _ u
    rcases lt_trichotomy l (↑j) with b|rfl|b
    · exact psi_level b _ _
    · exact psi_strict p g
    have w : (↑(j+1) : Idx) ≤ l := by
      cases l using WithTop.recTopCoe with
      | top => exact le_top
      | coe n => exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp b))
    rcases w.eq_or_lt with e|e
    · subst l
      exact (u.not_ge (le_psi _ _)).elim
    exact (u.not_ge ((le_psi _ 0).trans (psi_level e 0 _).le)).elim

/-- Hull controlling ordinal names. -/
def Hull (γ : O) (X : Set O) (x : O) : Prop :=
  ∀ i θ, γ < θ → (∀ {z}, z ∈ X → C θ i z) → C θ i x

theorem Hull.name (h : x ∈ X) : Hull γ X x := fun _ _ _ m => m h

theorem Hull.rebase (h : Hull γ X x) (k : γ ≤ δ) (m : ∀ z ∈ X, Hull δ Y z) :
    Hull δ Y x := fun i θ t u => h i θ (k.trans_lt t) (fun e => m _ e i θ t u)

theorem Hull.mono (h : Hull γ X x) (k : γ ≤ δ) (m : X ⊆ Y) : Hull δ Y x :=
  h.rebase k fun _ e => Hull.name (m e)

theorem Hull.add (h : Hull γ X x) (g : Hull γ X y) : Hull γ X (x+y) :=
  fun i θ t u => (h i θ t u).add (g i θ t u)

theorem Hull.psi (h : Hull γ X x) (g : x ≤ γ) (p : C x i x) : Hull γ X (psi i x) :=
  fun i θ t u => C.collapse (g.trans_lt t) (h i θ t u) p

theorem Hull.zero : Hull γ X 0 := fun _ _ _ _ => C.base (Ω_pos _)

theorem Hull.cardinal (h : 0 < γ) (i : Idx) : Hull γ X (Ω i) := by
  rw [← psi_zero]
  exact Hull.zero.psi h.le (C.base (Ω_pos _))

theorem Hull.one (h : 0 < γ) : Hull γ X 1 := Ω_zero ▸ Hull.cardinal (X := X) h ↑(0:ℕ)

theorem C.one (h : 0 < γ) : C γ i 1 := by
  rw [← Ω_zero,← psi_zero]
  exact .collapse h (.base (Ω_pos _)) (.base (Ω_pos _))

theorem cost_closed (h : x < κo (j+2)) (a : C θ i x) (l : Λ ≤ θ) :
    C θ i (ψ (j+2) x) :=
  .collapse (h.trans_le ((below_limit _).le.trans l)) a (.base h)

#print axioms C.lower

end
end SCG.Buchholz
