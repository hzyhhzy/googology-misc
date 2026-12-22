import SCGPool

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- A bound at the preceding cardinal, including the empty history. -/
def Light (D : Family P A) (R : A → A → Prop) :=
  ∃ g : Gauge D R Λ, ∀ s, g.val s [] ≤ κo j

theorem Light.ranked (h : Light D R) : Ranked D R Λ := ⟨h.choose⟩

theorem Light.fixed (h : Light D R) : Fixed D R := Fixed.low h.ranked

namespace Parts
variable {T : Parts D R} {v w : List (A × O)}

open History

/-- The one-step theorem may choose its own finite bound. Taking the sum
of all frames first resolves the dependence of the histories on that bound. -/
theorem induction (T : Parts D R)
    (g : ∀ {Q : Frame (j+1)} (f : Base P Q) (Y : Family Q A),
      (∀ s x, Y.on s x → D.on (f.atP s) x) → Light Y R →
        Fixed (T.assembled f Y) R) : Fixed D R := by
  let F := fun n => frame T (budget n)
  let f : Base P (Frame.pool F) :=
    Frame.project F P (Nat.le_succ _) (fun n => project T (budget n))
  let Y := Frame.family F (fun n => parts T (budget n))
  have y : Light Y R := ⟨Frame.gauge F (fun n => gauge T (budget n)),fun _ => le_rfl⟩
  have c : ∀ s x, Y.on s x → D.on (f.atP s) x :=
    fun s _ h => History.on (h := s.2) h
  obtain ⟨n,⟨r⟩⟩ := g f Y c y
  let z : Gauge (T.assembled (project T (budget n)) (parts T (budget n))) R (budget n) :=
    r.pull (Frame.into F n)
  exact Fixed.of_ranked ((measure z).rank (budget_large _) (budget_ctrl _)) (fee_le _ _)

#print axioms induction

end Parts

end
end SCG.Upper
