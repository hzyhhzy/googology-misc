import HardyGM.SubPrice
import HardyGM.Settled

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {F' : ℕ → Fare} {θ' n' : ℕ → ℕ}

theorem tags_uniform (h : Costs.Uniform F') (u : Tame θ') :
    Costs.Uniform (fun p => localFee (F' p) (θ' p)) := by
  refine ⟨h.margin,(Tame.const 2).add h.steps,?_,?_⟩
  · obtain ⟨f,b,m⟩ := h.initial
    have r := patterns_tame.comp u
    exact ⟨_,b.add r.upper.tame,fun p t s i j =>
      Nat.add_le_add (m _ _ _ i j) ((r.dominated p).trans (r.upper.mono i))⟩
  obtain ⟨f,b,m⟩ := h.gain
  exact ⟨_,b.mul (Tame.const 13),fun p t s i j => Nat.mul_le_mul_right _ (m _ _ _ i j)⟩

theorem outline_uniform (h : Costs.Uniform F') (u : Tame n') :
    Costs.Uniform (fun p => subFee (F' p) (n' p)) := by
  refine ⟨h.margin.max (Tame.const 1),(h.steps.max (Tame.const 5)).add (Tame.const 1),?_,?_⟩
  · obtain ⟨f,b,m⟩ := h.initial
    have r := code_tame.comp u
    exact ⟨_,b.add r.upper.tame,fun p t s i j =>
      Nat.add_le_add (m _ _ _ i j) ((r.dominated p).trans (r.upper.mono i))⟩
  obtain ⟨f,b,m⟩ := h.gain
  exact ⟨_,(b.max arm_tame.upper.tame).add (Tame.const 8),fun p t s i j =>
    Nat.add_le_add_right (max_le_max (m _ _ _ i j) (arm_tame.upper.mono j)) _⟩

theorem settled_uniform (h : Costs.Uniform F') (u : Tame θ') :
    Costs.Uniform (fun p => settledFee (F' p) (θ' p)) :=
  (tags_uniform h u).tangles u

theorem settled_margin (F : Fare) (θ n : ℕ) :
    (settledFee (subFee F n) θ).margin = 3*θ+5+max F.margin (3*θ+6) := by
  unfold settledFee
  rw [tangle_margin]
  change 3*θ+5 + max (max F.margin 1) (3*θ+6) = _
  omega

end PaintCost
#print axioms PaintCost.settled_uniform
#print axioms PaintCost.settled_margin
end
end SCG.Hardy
