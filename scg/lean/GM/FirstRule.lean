import GM.Loop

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


def Handled (D : Family P A) (R : A → A → Prop) (γ : O) :=
  ∀ {Q : Frame (j+1)} (f : Base P Q), Imports f γ → Ranked (D.pull f) R γ

theorem handled_smaller (u : a ≤ Ω₃) (w : (internal a).start ≤ γ)
    (h : ∀ {Q : Frame (j+1)} (f : Base P Q), Imports f γ →
      ∃ b < a, Paid (internal b) (D.pull f) R) : Handled D R γ := by
  intro _ f e
  obtain ⟨b,v,p⟩ := h f e
  exact Ranked.mono (p.next v u) w

theorem handled_zero (w : Λ + Λ ≤ γ)
    (h : ∀ {Q : Frame (j+1)} (f : Base P Q), Imports f γ →
      Paid (internal 0) (D.pull f) R) : Handled D R γ :=
  fun f e => (h f e).below (by simpa only [internal,psi_zero] using w)

theorem Imports.earlier {f : Base P Q} (h : Imports f (ticket b0 j a))
    (k : b < a) (d : Ranked D R (ticket b0 j (b+1))) :
    Light (D.pull f) R := h.use d (ticket_mono b0 j (Order.succ_le_iff.mpr k))

/-- One full step, including the exceptional class handled before
choosing a first object. The residual tariff may be chosen afterwards. -/
theorem first_rule (u : a < κo (j+6)) (v : Visible b0 P)
    (c : ∀ s, Hull Λ (P.names s) a) (b : Λ + Λ ≤ b0.start) (small : A → Prop)
    (low : Handled (D.subset small) R (ticket b0 j a))
    (high : ∀ s x, D.on s x → ¬small x →
      Handled ((D.subset (fun y => ¬small y)).rest R s x) R (ticket b0 j a)) :
    Ranked D R (ticket b0 j (a+1)) := by
  have l := ticket_large b0 j a
  have k : ∀ s, Hull Λ (P.names s) (ticket b0 j a) := fun s => ticket_ctrl v u (c s)
  have m : ∀ s, Hull Λ (P.names s) (fee (ticket b0 j a) j) := fun s => fee_ctrl (k s)
  apply Ranked.mono _ (ticket_step b0 j u).le
  refine ranked_split (b.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    (fun s => (m s).add (Hull.one (Ω_pos _))) small
    (Ranked.mono (discharge l k low) le_self_add) ?_
  refine first_rank (l.trans le_self_add) m ?_
  intro s x d
  exact discharge l (fun t => k t.val) (high _ _ d.1 d.2)

#print axioms first_rule
#print axioms handled_smaller

end
end SCG.Upper
