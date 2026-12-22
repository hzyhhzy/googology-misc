import HardyGM.PostEarly
import HardyGM.Clock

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

variable {w : Lane}

theorem Posted.borrow (v : Shown P M w.start c) (l : j ≤ w.top)
    (h : Priced E S γ M d g) (u : γ ≤ w.step i) (r : A → B → Prop)
    (on : ∀ s x, D.on s x → ∃ y, E.on s y ∧ r x y ∧ d+g y ≤ f x)
    (back : ∀ x y b e, r x b → r y e → S b e → R x y) :
    Posted w c D R M (i+1) (fun x => f x+7) := by
  refine Posted.unload v l ?_
  intro Q q N p t b
  have a := (Cargo.use q b h u).priced.enlarge (w.largeAt i) (Nat.zero_le (w.setup c i))
  exact a.represent r (fun s => on (q.atP s)) back

theorem Lane.ticket_le (w : Lane) {b₀ : Charge} (h : b₀.start ≤ w.step i)
    (r : j+4 ≤ w.top) (a : O) :
    ticket b₀ j a ≤ w.step (i+1) := by
  have e := (ψ_small (j+6) a).trans_le
    (show κo (j+6+1) ≤ κo (w.top+3) from by
      rcases (show j+6+1 ≤ w.top+3 by omega).eq_or_lt with h|h
      · rw [h]
      exact (level_lt h).le)
  exact add_le_add h e.le

theorem ticket_gap {b₀ : Charge} (h : b₀.start + Λ ≤ γ) (j : ℕ) (a : O) :
    ticket b₀ j a ≤ γ :=
  (add_le_add_right ((ψ_small (j+6) a).trans (below_limit _)).le _).trans h

#print axioms Posted.borrow
#print axioms Lane.ticket_le

end
end SCG.Hardy
