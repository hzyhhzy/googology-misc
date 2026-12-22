import HardyGM.Tangle
import HardyTameProfile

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

open Costs Rotated TreesOf
namespace TameOn
variable {F G H : ℕ → Amplifier} {f : ℕ → ℕ}

theorem via (a : TameOn F) (b : TameOn G) (r : ∀ p t, H p t ≤ F p (G p t)) : TameOn H := by
  obtain ⟨f,u,a⟩ := a
  obtain ⟨g,v,b⟩ := b
  exact ⟨_,u.comp (Tame.var.max v),fun p t n i j => (r p t).trans
    (a _ _ _ (i.trans (le_max_left ..)) ((b _ _ _ i j).trans (le_max_right ..)))⟩

theorem shift_one (a : TameOn F) (r : ∀ p t, H p t ≤ F p (t+1)*9) : TameOn H := by
  obtain ⟨f,u,a⟩ := a
  exact ⟨_,(u.comp (Tame.var.add (Tame.const 1))).mul (Tame.const 9),fun p t n i j =>
    (r p t).trans (Nat.mul_le_mul_right _ (a _ _ _ (i.trans (Nat.le_succ _))
      (Nat.succ_le_succ j)))⟩

theorem constant (a : Tame f) (r : ∀ p t, H p t ≤ f p) : TameOn H :=
  ⟨_,a.upper.tame,fun p t _ i _ => (r p t).trans ((a.dominated p).trans (a.upper.mono i))⟩

theorem hi (a : TameOn F) (b : TameOn G) :
    TameOn (fun p => higher (F p) (G p)) := by
  obtain ⟨f,u,h⟩ := a
  obtain ⟨g,v,k⟩ := b
  exact ⟨_,u.max v,fun _ _ _ i j => max_le_max (h _ _ _ i j) (k _ _ _ i j)⟩

theorem plusFive (a : TameOn F) :
    TameOn (fun p => addFive (F p)) := by
  obtain ⟨f,u,h⟩ := a
  exact ⟨_,u.add (Tame.const 5),fun _ _ _ i j => Nat.add_le_add_right (h _ _ _ i j) _⟩

theorem stretch_by (a : TameOn F) :
    TameOn (fun p => ⟨⟨fun n => F p (Costs.stretch n),
      fun _ _ l => (F p).mono (Costs.stretch.mono l),fun _ => (F p).pos _⟩,
      (F p).tame.comp Costs.stretch.tame⟩) :=
  a.via (fixed Costs.stretch) (fun _ _ => le_rfl)

theorem tree {C : ℕ → Fare} (a : TameOn (fun p => (single (C p)).gain)) :
    TameOn (fun p => treeGain (C p)) := by
  obtain ⟨f,u,h⟩ := a
  exact ⟨_,uniform_main.upper.tame.comp (Tame.var.max u),fun _ _ _ i j =>
    uniform_main.upper.mono (max_le_max j (h _ _ _ i j))⟩

end TameOn
namespace Costs

structure Uniform (F : ℕ → Fare) : Prop where
  margin : Tame (fun p => (F p).margin)
  steps : Tame (fun p => (F p).steps)
  initial : TameOn (fun p => (F p).initial)
  gain : TameOn (fun p => (F p).gain)

namespace Uniform
variable {F G : ℕ → Fare}

theorem fixed (f : Fare) : Uniform (fun _ => f) :=
  ⟨Tame.const _,Tame.const _,TameOn.fixed _,TameOn.fixed _⟩

theorem detached (a : Uniform F) : Uniform (fun p => Costs.detach (F p)) :=
  ⟨a.margin,(Tame.const 2).add a.steps,a.initial,a.gain.shift_one (fun _ _ => le_rfl)⟩

theorem option (a : Uniform F) (b : Uniform G) :
    Uniform (fun p => choice (F p) (G p)) :=
  ⟨a.margin.max b.margin,(a.steps.max b.steps).add (Tame.const 1),
    a.initial.hi b.initial,(a.gain.hi b.gain).plusFive⟩

theorem roots (a : Uniform F) : Uniform (fun p => eitherRoot (F p)) :=
  a.option a.detached

theorem together (a : Uniform F) (b : Uniform G) :
    Uniform (fun p => joined (F p) (G p)) :=
  ⟨a.margin.max b.margin,(b.steps.add (Tame.const 1)).add a.steps,
    a.initial.hi b.initial,a.gain.stretch_by.mul b.gain.plusFive⟩

theorem node (a : Uniform F) : Uniform (fun p => single (F p)) :=
  a.together (fixed blank)

end Uniform
end Costs

#print axioms Costs.Uniform.node
end
end SCG.Hardy
