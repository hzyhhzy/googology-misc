import HardyGM.Amounts

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

/-- One cardinal interval supplies arbitrarily many fees at all frame
    levels up to a fixed maximum. The stage count does not enter the
    outer ordinal subscript. -/
structure Lane where
  start : O
  large : Λ ≤ start
  top : ℕ

namespace Lane
variable (W : Lane)

def step : ℕ → O
  | 0 => W.start
  | n+1 => step n + κo (W.top+3)

theorem before (n : ℕ) : W.step n < W.start + κo (W.top+4) := by
  have a : ∃ d < κo (W.top+4), W.step n = W.start+d := by
    induction n with
    | zero => exact ⟨0,Ω_pos _,(add_zero _).symm⟩
    | succ n ih =>
      obtain ⟨d,u,v⟩ := ih
      exact ⟨_,Ω_principal _ u (level_lt (show W.top+3 < W.top+4 by omega)),
        by rw [step,v,add_assoc]⟩
  obtain ⟨d,u,v⟩ := a
  rw [v]
  exact add_lt_add_right u _

theorem monotone : Monotone W.step := by
  apply monotone_nat_of_le_succ
  exact fun _ => le_self_add

theorem largeAt (n : ℕ) : Λ ≤ W.step n := W.large.trans (W.monotone (Nat.zero_le n))

theorem feeStep (l : j ≤ W.top) (n : ℕ) : fee (W.step n) j ≤ W.step (n+1) := by
  refine add_le_add_right ?_ _
  rcases l.eq_or_lt with h|h
  · rw [h]
  exact (level_lt (Nat.add_lt_add_right h _)).le

theorem shown (u : Shown P M W.start c) (n : ℕ) :
    Shown P M (W.step n) (c+W.top+3+n) := by
  induction n with
  | zero => exact u.raise (by omega)
  | succ n ih =>
    refine ⟨fun s => (ih.ctrl s).add (Hull.cardinal (Ω_pos _) _),fun s => ?_⟩
    exact (ih.short s).add (Short.cardinal (by omega))

def charge (b₀ : Charge) (n : ℕ) : Lane := ⟨b₀.start,b₀.large,n⟩

theorem upper (b₀ : Charge) (n i : ℕ) :
    (charge b₀ n).step i ≤ Upper.limit b₀ (n+4) :=
  ((charge b₀ n).before i).le.trans (limit_base ..)

theorem cost_lt {b : O} (v : W.start + Λ ≤ b) (n : ℕ) : W.step n < b :=
  (W.before n).trans_le ((add_le_add_right (below_limit (W.top+4)).le _).trans v)

end Lane

variable {W : Lane}

abbrev Billing (W : Lane) (D : Family P A) (R : A → A → Prop)
    (M : P.Pt → ℕ) (i c : ℕ) (f : A → ℕ) := Priced D R (W.step i) M c f

theorem Billing.more {h' : A → ℕ} (h : Billing W D R M i c f) (v : i ≤ n) (u : c ≤ d)
    (l : ∀ x, f x ≤ h' x) : Billing W D R M n d h' :=
  h.relax u (W.monotone v) (fun _ => le_rfl) l

theorem Billing.next (v : Priced D R (fee (W.step i) j) M c f) (l : j ≤ W.top) :
    Billing W D R M (i+1) c f := v.enlarge (W.feeStep l i) le_rfl

#print axioms Lane.before
#print axioms Lane.shown
#print axioms Billing.next

end
end SCG.Hardy
