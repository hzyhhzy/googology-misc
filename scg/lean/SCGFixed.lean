import SCGMinimal

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- The top prefix H of the proposed argument of ψ₀. -/
abbrev apex : O := Λ * Ω₃
def budget (n : ℕ) := apex + κo n

theorem apex_large : Λ ≤ apex := by
  rw [apex,← psi_top_Ω₃]
  exact le_psi _ _

theorem apex_ctrl : Hull Λ ∅ apex := by
  rw [apex,← psi_top_Ω₃]
  exact (Hull.cardinal (Ω_pos _) _).psi Ω₃_lt_Λ.le (.base Ω₃_lt_Λ)

theorem budget_large (n : ℕ) : Λ ≤ budget n := apex_large.trans le_self_add

theorem budget_ctrl (n : ℕ) : Hull Λ ∅ (budget n) :=
  apex_ctrl.add (Hull.cardinal (Ω_pos _) _)

theorem budget_lt (n : ℕ) : budget n < Λ * (Ω₃ + 1) := by
  rw [mul_add,mul_one]
  exact add_lt_add_right (below_limit _) _

theorem budget_mono : Monotone budget := by
  apply StrictMono.monotone
  intro m n l
  exact add_lt_add_right (level_lt l) _

theorem fee_le (n j : ℕ) : fee (budget n) j ≤ budget (max n (j+3) + 1) := by
  unfold budget fee
  rw [add_assoc]
  exact (add_lt_add_right (Ω_principal _ (level_lt (show n < max n (j+3)+1 by omega))
    (level_lt (by omega))) _).le

def Fixed (D : Family P A) (R : A → A → Prop) : Prop :=
  ∃ n, Ranked D R (budget n)

theorem Fixed.pull (h : Fixed D R) (f : Base P Q) : Fixed (D.pull f) R := by
  obtain ⟨n,⟨g⟩⟩ := h
  exact ⟨n,⟨g.pull f⟩⟩

theorem Ranked.mono (h : Ranked D R γ) (l : γ ≤ δ) : Ranked D R δ :=
  h.map fun g => g.raise l

theorem Fixed.of_ranked (h : Ranked D R γ) (l : γ ≤ budget n) : Fixed D R :=
  ⟨n,Ranked.mono h l⟩

theorem Fixed.low (h : Ranked D R Λ) : Fixed D R :=
  ⟨0,Ranked.mono h (budget_large _)⟩

theorem Fixed.pair (h : Fixed D R) (k : Fixed E S) :
    ∃ n, Ranked D R (budget n) ∧ Ranked E S (budget n) := by
  obtain ⟨a,g⟩ := h
  obtain ⟨b,f⟩ := k
  exact ⟨max a b,Ranked.mono g (budget_mono (le_max_left ..)),
    Ranked.mono f (budget_mono (le_max_right ..))⟩

theorem Fixed.rename {f : A → B} (h : Fixed E S)
    (e : ∀ s x, D.on s x → E.on s (f x))
    (r : ∀ s x y, D.on s x → D.on s y → S (f x) (f y) → R x y) : Fixed D R := by
  obtain ⟨n,⟨g⟩⟩ := h
  have fresh {s l x} (t : Live D R s (x::l)) : Fresh S (l.map f) (f x) :=
    Fresh.reflect t.bad.2 (fun y a => r _ _ _ (t.tail.all _ a)
      (t.all x (List.mem_cons_self ..)))
  have ok {s l} (t : Live D R s l) : Live E S s (l.map f) := by
    induction l with
    | nil => exact Live.nil _
    | cons x l ih =>
      exact (ih t.tail).cons (e s x (t.all _ (List.mem_cons_self ..))) (fresh t)
  exact ⟨n,⟨{
    val s l := g.val s (l.map f)
    bound t := g.bound (ok t)
    ctrl t := g.ctrl (ok t)
    mono p t := g.mono p (ok t)
    step t := g.step (ok t)
  }⟩⟩

end
end SCG.Upper
