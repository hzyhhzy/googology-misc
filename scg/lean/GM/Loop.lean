import GM.Internal

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {b0 : Charge}


/-- The inner induction covers changes of surface, cuffs and boundary
subdivisions. Its height can exceed the internal alphabet counter,
but all the additional charges lie below Λ. -/
def ticket (b0 : Charge) (j : ℕ) (x : O) := b0.start + ψ (j+6) x

theorem ticket_large (b0 : Charge) (j : ℕ) (a : O) : Λ ≤ ticket b0 j a :=
  b0.large.trans le_self_add

theorem ticket_mono (b0 : Charge) (j : ℕ) {a b : O} (h : a ≤ b) :
    ticket b0 j a ≤ ticket b0 j b := add_le_add_right (psi_mono _ h) _

theorem ticket_step (b0 : Charge) (j : ℕ) (u : a < κo (j+6)) :
    fee (fee (ticket b0 j a) j + 1) j < ticket b0 j (a+1) := by
  have v : a < a+1 := Order.lt_succ _
  have w := psi_strict (C.base u) v
  have k : κo (j+3) < ψ (j+6) (a+1) :=
    (level_lt (show j+3 < j+6 by omega)).trans_le (le_psi _ _)
  have p : Principal (ψ (j+6) (a+1)) := psi_principal _ _
  unfold ticket fee
  rw [add_assoc b0.start,add_assoc b0.start,add_assoc b0.start]
  exact add_lt_add_right (p (p (p w k) ((one_lt_k (j+2)).trans k)) k) _

theorem ticket_ctrl (v : Visible b0 P) (h : a < κo (j+6))
    (c : Hull Λ (P.names s) a) : Hull Λ (P.names s) (ticket b0 j a) :=
  (v s).add (c.psi (h.trans (below_limit _)).le (.base h))

theorem ticket_finite (h : Ranked D R (ticket b0 j a)) (v : Visible b0 P) :
    Paid b0 D R := Paid.of_ranked (n := j+7) v h ((add_lt_add_right (ψ_small (j+6) a) _).le.trans
      (limit_base b0 (j+7)))

theorem fee_ctrl (c : Hull Λ (P.names s) γ) : Hull Λ (P.names s) (fee γ j) :=
  c.add (Hull.cardinal (Ω_pos _) _)

theorem ranked_split (b : Λ + Λ ≤ γ) (c : ∀ s, Hull Λ (P.names s) γ)
    (p : A → Prop) (h : Ranked (D.subset p) R γ)
    (g : Ranked (D.subset (fun x => ¬p x)) R γ) : Ranked D R (fee γ j) := by
  refine discharge ((le_self_add).trans b) c ?_
  intro Q f m
  have u : Visible (internal 0) Q := internal_visible (fun _ => Hull.zero) zero_le
  have z := Paid.split (D := D.pull f) ((m h).paid u) ((m g).paid u) p
    (fun _ _ t v => ⟨t,v⟩) (fun _ _ t v => ⟨t,v⟩)
  exact z.below (by simpa only [internal,psi_zero] using b)

#print axioms ticket_step
#print axioms ranked_split

end
end SCG.Upper
