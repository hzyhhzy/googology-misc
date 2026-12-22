import GM.LevelUp

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- A single extension makes every earlier gauge of cost at most γ
available at the next level. The alphabet and relation can vary. -/
def Imports (f : Base P Q) (γ : O) : Prop :=
  ∀ {B : Type} {E : Family P B} {S : B → B → Prop},
    Ranked E S γ → Light (E.pull f) S

theorem Imports.use {f : Base P Q} (h : Imports f γ) (c : Ranked E S δ) (d : δ ≤ γ) :
    Light (E.pull f) S := h (Ranked.mono c d)

theorem Imports.more {f : Base P Q} {i} {V : Frame i} (h : Imports f γ) (u : Base Q V) :
    ∀ {B : Type} {E : Family P B} {S : B → B → Prop}, Ranked E S γ →
      Ranked (E.pull (f.thenBase u)) S Λ := by
  intro B E S v
  obtain ⟨g,_⟩ := h v
  exact ⟨g.pull u⟩

open Parts.History

theorem discharge (b : Λ ≤ γ) (c : ∀ s, Hull Λ (P.names s) γ)
    (g : ∀ {Q : Frame (j+1)} (f : Base P Q), Imports f γ → Ranked (D.pull f) R γ) :
    Ranked D R (fee γ j) := by
  let T := noParts D R
  have w : Imports (project T γ) γ := by
    intro B E S v
    exact prior_light T (Classical.choice v)
  obtain ⟨y⟩ := g (project T γ) w
  let z : Gauge (T.assembled (project T γ) (parts T γ)) R γ := {
    val := y.val
    bound h := y.bound ⟨h.bad,fun _ m => (h.all _ m).1⟩
    ctrl h := y.ctrl ⟨h.bad,fun _ m => (h.all _ m).1⟩
    mono e h := y.mono e ⟨h.bad,fun _ m => (h.all _ m).1⟩
    step h := y.step ⟨h.bad,fun _ m => (h.all _ m).1⟩
  }
  exact (measure z).pricedRank b c

theorem Paid.below {c : Charge} (h : Paid c D R) (u : c.start + Λ ≤ γ)
    (k : c.rising = false := by rfl) :
    Ranked D R γ := by
  obtain ⟨n,a⟩ := h.cost
  unfold limit at a
  rw [k] at a
  exact Ranked.mono a ((add_lt_add_right (below_limit n) c.start).le.trans u)

theorem Paid.change {c d : Charge} (h : Paid c D R) (v : Visible d P) (u : c.start ≤ d.start)
    (k : c.rising = false := by rfl) :
    Paid d D R := by
  obtain ⟨n,a⟩ := h.cost
  unfold limit at a
  rw [k] at a
  exact Paid.of_ranked v a ((add_le_add_left u (κo n)).trans (limit_base d n))

#print axioms discharge
#print axioms Paid.below

end
end SCG.Upper
