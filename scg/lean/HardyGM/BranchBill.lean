import HardyGM.StepLaw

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

def headroom (W : Load) (T : StepRate) (u : Amplifier) (x : ℕ) :=
  u (W.space T x x)

def entry (W : Load) (T : StepRate) (u : Amplifier) (x : ℕ) :=
  startup (ceiling u (W.space T x x)) (W.space T x x) (headroom W T u x)

/-- All data are passed to the lifted frame before taking the local
    estimate. One admissible size and one price are recorded per item. -/
def Branch (J : Family P (Slip A)) (R : A → A → Prop) (M : P.Pt → ℕ) (γ : O)
    (W : Load) (T : StepRate) (u : Amplifier) (x : ℕ) :=
  ∀ {Q : Frame (j+1)} (f : Base P Q) (N : Q.Pt → ℕ),
    (∀ s, M (f.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) → Cargo f M N γ →
    ∃ (C : Roster Q A) (b : O),
      Λ ≤ b ∧ b+Λ ≤ γ ∧ Shown Q N b (headroom W T u x) ∧
      Check C R N ⟨b,headroom W T u x⟩ (ceiling u (W.space T x x)) ∧
      ∀ s y, J.on (f.atP s) y →
        (C.part y.time (u (W.space T x y.time)) (u (W.space T x y.time)*y.price)).on s y.val

theorem StepLaw.enter_le (r : StepLaw u T) (a : 0 < W.cuffs)
    (f : 0 < W.floor) (l : x = 0 ∨ W.floor ≤ x) :
    headroom W T u x+entry W T u x ≤ W.back T x :=
  (r.enter _).trans (Load.space_back a f l T)

theorem Branch.covered (r : StepLaw u T) (a : 0 < W.cuffs)
    (l : x = 0 ∨ W.floor ≤ x) (room : j ≤ W.size 0)
    (on : ∀ s y, J.on s y → x ≤ y.time) (h : Branch J R M γ W T u x) :
    Covered J (relates R) γ M (entry W T u x)
      (fun y => W.pay T y.time*y.price) := by
  intro Q f N w l' g
  obtain ⟨C,b,k,v,m,p,e⟩ := h f N w l' g
  let y := W.space T x x
  have d : j+1 ≤ y := Nat.succ_le_of_lt
    ((room.trans (W.grow (Nat.zero_le x))).trans_lt (W.space_size T x x))
  have u' : Draw (J.pull f) Slip.val C 0 Slip.time
      (fun t => u (W.space T x t.time)*t.price) (fun t => u (W.space T x t.time)) :=
    ⟨e,fun _ => Nat.mul_pos (u.pos _) (Slip.pos _),fun _ _ _ => Nat.zero_le _,r.size W x⟩
  have q := Check.direct (C := C) (R := R) p k v m le_rfl le_rfl u'
  have z := q.enlarge le_rfl ((FitsFee.refl _).start d le_rfl)
  refine z.rename id (fun _ _ r => r) ?_ (fun _ _ _ _ _ t => t)
  intro s t i
  have j' := on _ _ i
  have b := W.space_mono T x j'
  have o := (ceiling_mono u b).item (d.trans b)
    (le_refl (u (W.space T x t.time)))
  have w := (Nat.mul_le_mul_right _ o).trans ((r.each _).trans
    (Load.space_budget a l j' T))
  exact (Nat.mul_assoc _ _ t.price).ge.trans (Nat.mul_le_mul_right _ w)

end Costs
#print axioms Costs.Branch.covered

end
end SCG.Hardy
