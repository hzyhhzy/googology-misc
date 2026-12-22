import HardyGM.Ceiling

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

def here (P : Frame j) : Base P P := ⟨id,le_rfl,fun h => h,fun _ => Set.Subset.rfl⟩

def cash (F : Fare) (j d : ℕ) :=
  d + (j+F.margin+3) + F.initial (j+F.margin)

def startup (F : Fare) (j d : ℕ) :=
  (cash F j d+(j+F.margin)+32+F.steps)^2

def multiplier (F : Fare) (j z : ℕ) :=
  F.gain (F.initial (j+F.margin)+z)

theorem max_start (k : Uniform U) {J D : ℕ → ℕ} (a : Tame J) (b : Tame D) :
    Tame (fun n => startup (U n) (J n) (D n)) :=
  let t := a.add k.margin
  (((((b.add (t.add (Tame.const 3))).add (k.used t)).add t).add
    (Tame.const 32)).add k.steps).pow (Tame.const 2)

theorem max_mul (k : Uniform U) {J Z : ℕ → ℕ} (a : Tame J) (b : Tame Z) :
    Tame (fun n => multiplier (U n) (J n) (Z n)) := by
  obtain ⟨f,g,w⟩ := k.gain
  have p := ((k.used (a.add k.margin)).add b)
  exact (g.comp (Tame.var.max p)).of_le fun n =>
    w _ _ _ (le_max_left ..) (le_max_right ..)

theorem Check.direct (h : Check C R M u₀ F)
    (large : Λ ≤ γ) (cap : γ + Λ ≤ δ) (b : Shown P M γ d)
    (l : u₀.rank ≤ γ) (r : u₀.reserve ≤ d)
    (a : Draw D X C 0 time L z) :
    Priced D (Records (fun x y => R (X x) (X y)) time) δ M (startup F j d)
      (fun x => multiplier F j (z x)*L x) := by
  let w : Lane := ⟨γ,large,j+F.margin⟩
  let c := cash F j d
  let m := F.initial w.top
  have k : d ≤ c := by unfold c cash;omega
  have v : Ready F P M w c :=
    ⟨b.raise k,le_rfl,(Nat.le_add_left _ _).trans (Nat.le_add_right ..),Nat.le_add_left ..⟩
  have act : Active u₀ w c 0 :=
    ⟨l,((r.trans k).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right ..))).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩
  have t : Draw D X (C.pull (here P)) m time L (fun x => m+z x) :=
    ⟨fun _ _ e => C.more (Nat.le_add_left _ _) le_rfl (a.on _ _ e),a.pos,
      fun _ _ _ => Nat.le_add_right ..,a.clock.post (fun _ _ h => Nat.add_le_add_left h _)
        (fun _ => Nat.le_add_left ..)⟩
  have p := h (here P) X D v act (fun _ => le_rfl) t
  rw [Nat.zero_add] at p
  exact p.enlarge (w.cost_lt cap _).le le_rfl

end Costs
#print axioms Costs.Check.direct
#print axioms Costs.max_mul

end
end SCG.Hardy
