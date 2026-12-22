import HardyGM.UniformFee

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

open TreesOf Rotated
namespace Costs
namespace Uniform
variable {F : ℕ → Fare} {K p : ℕ → ℕ}

theorem trees (a : Uniform F) (u : Tame K) :
    Uniform (fun p => forest (F p) (K p)) := by
  have h : TameOn (fun p => Amplifier.const (K p + 1) (by omega)) :=
    TameOn.constant (u.add (Tame.const 1)) (fun _ _ => le_rfl)
  exact ⟨(u.add a.node.margin).add (Tame.const 1),
    u.exp.mul (a.node.steps.add (Tame.const 5)),a.node.initial.hi h,
    TameOn.tree a.node.gain⟩

theorem rotated (a : Uniform F) (u : Tame K) :
    Uniform (fun p => rotundRate (F p) (K p)) :=
  a.roots.trees (u.add (Tame.const 2))

theorem narrow (u : Tame K) : Uniform (fun p => narrowFee (K p)) := by
  have t := ((WidthCost.extra_tame.comp (u.add (Tame.const 1))).add u).add (Tame.const 8)
  exact ⟨u.add (Tame.const 5),width_overhead.comp u,TameOn.constant t (fun _ _ => le_rfl),
    TameOn.fixed wholeBill_tame.upper⟩

theorem light (u : Tame K) : Uniform (fun p => lightFee (K p)) :=
  narrow (((Tame.const 3).mul u).add (Tame.const 1))

theorem deep (a : Uniform F) (u : Tame K) :
    Uniform (fun p => deepFee (F p) (K p)) :=
  (a.together (light u)).rotated (((Tame.const 3).mul u).add (Tame.const 2))

theorem tangles (a : Uniform F) (u : Tame K) :
    Uniform (fun p => tangleFee (F p) (K p)) :=
  (a.deep u).option (light u)

theorem used (a : Uniform F) (u : Tame p) :
    Tame (fun k => (F k).initial (p k)) := by
  obtain ⟨f,b,g⟩ := a.initial
  exact (b.comp (Tame.var.max u)).of_le (fun k => g _ _ _ (le_max_left ..) (le_max_right ..))

end Uniform

theorem tangle_margin (F : Fare) (θ : ℕ) :
    (tangleFee F θ).margin = 3*θ+5+max F.margin (3*θ+6) := by
  change max (3*θ+2+2+max (max (max F.margin (3*θ+1+5))
    (max F.margin (3*θ+1+5))) 0+1) (3*θ+1+5) = _
  omega

end Costs

#print axioms Costs.Uniform.tangles
#print axioms Costs.tangle_margin
end
end SCG.Hardy
