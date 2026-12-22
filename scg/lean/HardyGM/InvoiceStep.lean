import HardyGM.BranchBill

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

open TreesOf
namespace Costs
variable {F G : Fare} {U V : ℕ → Fare} {u v : Amplifier} {K : ℕ → ℕ}

variable {u₀ : Credit} {I : Type} {D : Family P I} {time z L : I → ℕ}
  {C C' : Roster P A} {w : Lane} {X : I → A}

variable {T : StepRate} {W W' : Load} {t x : ℕ}

variable {J : Family P (Slip A)}

variable {b₀ : Charge} {small : A → Prop}

abbrev remain (C : Roster P A) (R : A → A → Prop) (small : A → Prop)
    (s : P.Pt) (x : Slip A) :=
  Records.tail (ledger C) (fun x y => R x.val y.val) Slip.time (small ∘ Slip.val) s x

def Opening (C : Roster P A) (R : A → A → Prop) (small : A → Prop)
    (M : P.Pt → ℕ) (γ : O) (W : Load) (T : StepRate) (u : Amplifier) :=
  Branch ((ledger C).subset (small ∘ Slip.val)) R M γ W T u 0

def After (C : Roster P A) (R : A → A → Prop) (small : A → Prop)
    (M : P.Pt → ℕ) (γ : O) (W : Load) (T : StepRate) (u : Amplifier) :=
  ∀ s x, (ledger C).on s x → ¬small x.val →
    ∃ d ≤ headroom W T u x.time*x.price,
      Branch (remain C R small s x) R (carryTo M s d) γ W T u x.time

/-- Branches need one-step estimates only. All startup and variable
    charges of the child surfaces are already included in the allowed
    source prices on those branches. -/
theorem invoice_step (r : StepLaw u T) (p : 0 < W.cuffs) (v : 0 < W.floor)
    (z : ∀ s x, (ledger C).on s x → W.floor ≤ x.time)
    (h : a < κo (j+6)) (m : Shown P M b₀.start n) (y : Shown P M a n)
    (b : n+j ≤ W.size 0) (small : A → Prop)
    (lo : Opening C R small M (ticket b₀ j a) W T u)
    (hi : After C R small M (ticket b₀ j a) W T u) :
    Invoice C R M (ticket b₀ j (a+1)) (W.opening T) (W.factor T) := by
  have l : j ≤ W.size 0 := by omega
  refine Records.individual (V := W) (T := T) (R := fun x y : Slip A => R x.val y.val)
    (time := Slip.time) (L := Slip.price) h m y b (small ∘ Slip.val) Slip.pos ?_ ?_
  · have e : entry W T u 0 ≤ W.setup T :=
      (Nat.le_add_left ..).trans (by
        simpa only [Load.back,ite_true] using r.enter_le p v (.inl rfl))
    intro Q f N w g i
    exact (Branch.covered r p (.inl rfl) l (fun _ _ _ => Nat.zero_le _) lo f N w g i).enlarge le_rfl e
  intro s x k i
  obtain ⟨d,t,a⟩ := hi s x k i
  have f := z _ _ k
  have e : headroom W T u x.time + entry W T u x.time ≤ W.pay T x.time := by
    simpa only [Load.back,ite_eq_right (Nat.ne_of_gt x.clock)] using r.enter_le p v (.inr f)
  refine ⟨d,entry W T u x.time,fun y => W.pay T y.time*y.price,?_,
    Branch.covered r p (.inr f) l ?_ a,fun _ _ _ => le_rfl⟩
  · have g := Nat.mul_le_mul_right x.price e
    rw [Nat.add_mul] at g
    exact (Nat.add_le_add t (Nat.le_mul_of_pos_right _ x.pos)).trans g
  exact fun _ _ i => (Records.later i).le

theorem Invoice.low {f : Base P Q}
    (r : StepLaw u T) (b : W.Low W' T)
    (a : Invoice C R M γ (W'.opening T) (W'.factor T))
    (q : Cargo f M N δ) (l : γ ≤ δ) :
    Check ((prepaid C (fun t => u (W.space T 0 t))).pull f) R N u₀ Rotated.blank :=
  fun g => Invoice.imported a q l (r.loan b) g

theorem Invoice.high {f : Base P Q}
    (r : StepLaw u T) (p : 0 < W.floor) (b : W.High W' T x)
    (a : Invoice C R M γ (W'.opening T) (W'.factor T))
    (q : Cargo f M N δ) (l : γ ≤ δ) :
    Check ((prepaid C (fun t => u (W.space T x t))).pull f) R N u₀ Rotated.blank :=
  fun g => Invoice.imported a q l (r.advance b p) g

end Costs
#print axioms Costs.invoice_step
#print axioms Costs.Invoice.low
#print axioms Costs.Invoice.high

end
end SCG.Hardy
