import HardyGM.BarePage
import HardyGM.FlexBranch
import GM.GlobeBound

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
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Set TreesOf Costs PaintCost
open LargeCore Cubic Restored Wallet SCG.Graph
namespace Plane
variable {p : ℕ} {Y : Family P (CutNode p)} {L : Envelope}
  {F : Fare} {x y : LargeCore p} {m : Mosaic x.graph} {σ : Option x.index → Spin}
  {k₀ : Bool × Spin} {w : Lane} {G : ℕ → Fare} {o : SurfaceOrientation Globe}

/-- Only non-root letters use capacity from the original decomposition.
They can be read at their parent's time after a change of port order. -/
def interior (Y : Family P (CutNode p)) : Family P (Stamped (Ink p)) where
  on s x := (Restored.children Y).on s x.2 ∧ ∀ y, x.2 = .marked y → y.size+1 ≤ x.1
  grow g u := ⟨(Restored.children Y).grow g u.1,u.2⟩

theorem meter (a : Rooted Y CutNode.rel M (chargeAt CutNode.size L)) :
    Metered (interior Y) (Stamped.rel (· ≤ ·)) M 0 (Core.price L) (κo j) := by
  have get : ∀ s x, (interior Y).on s x → ∃ y, Y.on s y ∧ x.2 = Ink.marked y ∧
      L (y.size+1) ≤ Core.price L x := by
    rintro s ⟨t,x⟩ ⟨⟨y,u,_,e⟩,b⟩
    exact ⟨y,u,e.symm,(L.mono (b y e.symm)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))⟩
  refine a.cap.encode ⟨fun _ x y => x.2 = Ink.marked y,fun _ e => e,?_,?_⟩ get
  · intro s x d
    obtain ⟨y,u,e,_⟩ := get _ _ d
    exact ⟨y,u,e⟩
  intro s x y v w b c d
  exact Stamped.intro fun _ => by rw [b,c];exact d

theorem funding (r : Ready (BareRate.readFee F) P M w c)
    (l : j ≤ 3) (k : apex ≤ w.step 2)
    (a : Rooted Y CutNode.rel M (chargeAt CutNode.size L)) :
    BareRate.Funding (Core.labels Y) (interior Y) Ink.root (Core.price L) (Core.price L)
      M w c 2 (κo j) := by
  refine BareRate.fund r k (Core.charge r.seen ((Nat.le_add_right ..).trans r.room)
    ((by omega : 1 ≤ w.top+3).trans r.start) a) (meter a) ?_ ?_
  · rcases l.eq_or_lt with rfl|v
    · exact le_rfl
    exact (level_lt v).le
  rintro s ⟨t,x⟩ ⟨⟨y,u,_,e⟩,b⟩ h
  change Ink.marked y = x at e
  subst x
  exact h

theorem sitting (L : Envelope) (a : (active Y).on s x)
    (h : ∀ v, v ≠ none → paths x.graph v none (σ v)) (v : Option x.index) :
    (permit (interior Y) (Core.price L) (peak x) (9*L (peak x))).on s (hue x σ v) ∨
    (permit (Core.labels Y) (Core.price L) (peak x) (9*L (peak x))).on s (hue x σ v) ∧
      Ink.root ≤ hue x σ v := by
  cases v with
  | none => exact Or.inr ⟨⟨⟨trivial,fun _ h => by cases h⟩,le_rfl⟩,le_rfl⟩
  | some i =>
    have b := (Restored.inside a σ h (some i)).resolve_right (fun u => u.2)
    refine .inl ⟨⟨b,?_⟩,le_rfl⟩
    intro y e
    change Ink.marked (Ink.turn (σ (some i)).symm (x.plan.child i)) = Ink.marked y at e
    cases e
    exact (x.plan.edge i).1

theorem member (L : Envelope) (a : (active Y).on s x)
    (p : ∀ v, m.aligned o v (σ v)) (h : ∀ v, v ≠ none → paths x.graph v none (σ v)) :
    (Mosaic.pool (permit (Core.labels Y) (Core.price L) (peak x) (9*L (peak x)))
      (permit (interior Y) (Core.price L) (peak x) (9*L (peak x))) o Ink.root).on s
      (portrait x m σ) :=
  m.member σ _ Ink.root p (Restored.rare x σ) (sitting L a h)

end Plane
#print axioms Plane.funding
#print axioms Plane.member

end
end SCG.Hardy
