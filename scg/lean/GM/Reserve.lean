import GM.MeterSum
import GM.SurfaceCost

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

open Hessenberg
variable {g g' : ℕ} {X : Set O}

/-- Below the top cut a change of orientability can require two copies of
the ternary labels. The recursion charges this to the genus that was lost. -/
def reserve : ℕ → O → O
  | 0,a => 1 + a
  | g+1,a => reserve g (plus a a) + 1

theorem reserve_finite {i : Idx} (e : 1 < Ω i) (g : ℕ) (d : a < Ω i) :
    reserve g a < Ω i := by
  induction g generalizing a with
  | zero => exact Ω_principal _ e d
  | succ g ih => exact Ω_principal _ (ih (plus_small _ d d)) e

theorem reserve_pos (g : ℕ) (a : O) : 0 < reserve g a := by
  cases g
  · exact zero_lt_one.trans_le le_self_add
  exact zero_lt_one.trans_le le_add_self

theorem reserve_strict (g : ℕ) : StrictMono (reserve g) := by
  induction g with
  | zero =>
    intro a b h
    exact add_lt_add_right h _
  | succ g ih =>
    intro a b h
    have u := ih (((plus_left a) h).trans (plus_right b h))
    exact Order.succ_lt_succ u

theorem reserve_level (a : O) : StrictMono (fun g => reserve g a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have v : a ≤ plus a a := by
    simpa using (plus_right a).monotone (show (0 : O) ≤ a from bot_le)
  exact ((reserve_strict n).monotone v).trans_lt (Order.lt_succ _)

theorem reserve_smaller (l : g' < g) (v : b ≤ plus a a) :
    reserve g' b < reserve g a :=
  ((reserve_strict g').monotone v).trans_lt
    ((Order.lt_succ _).trans_le ((reserve_level a).monotone l))

theorem reserve_name (g : ℕ) (h : Hull Λ X a) : Hull Λ X (reserve g a) := by
  induction g generalizing a with
  | zero => exact (Hull.one (Ω_pos _)).add h
  | succ g ih => exact (ih (controlled h h)).add (Hull.one (Ω_pos _))

theorem internal_vis (c : ∀ s, Hull Λ (P.names s) a) (d : a < Λ) :
    Visible (internal a) P :=
  fun s => (c s).psi d.le (.base d)

theorem gap_to_limit (d : a < b) (t : b ≤ Λ) :
    (internal a).start + Λ < (internal b).start := by
  have k := psi_strict (i := ⊤) (C.base (d.trans_le t)) d
  exact psi_principal _ _ k ((le_psi _ _).trans_lt k)

theorem large_internal (d : 0 < b) (t : b ≤ Λ) : Λ + Λ ≤ (internal b).start := by
  simpa [internal,psi_zero] using (gap_to_limit d t).le

theorem Paid.descend (h : Paid (internal a) D R) (d : a < b) (t : b ≤ Λ) :
    Ranked D R (internal b).start := h.below (gap_to_limit d t).le

theorem reserve_lt {d : O} (h : d < Λ) (g : ℕ) : reserve g d < Λ :=
  reserve_finite ((one_lt_k 0).trans (below_limit _)) g h

theorem reserve_sharp {d : O} (h : d < Ω₃) (g : ℕ) : reserve g d < Ω₃ :=
  reserve_finite (one_lt_k 2) g h

theorem handled_below (u : a ≤ Λ) (w : (internal a).start ≤ γ)
    (h : ∀ {Q : Frame (j+1)} (f : Base P Q), Imports f γ →
      ∃ b < a, Paid (internal b) (D.pull f) R) : Handled D R γ := by
  intro _ f e
  obtain ⟨b,v,p⟩ := h f e
  exact Ranked.mono (p.descend v u) w

#print axioms reserve_sharp
#print axioms reserve_smaller
#print axioms handled_below

end
end SCG.Upper
