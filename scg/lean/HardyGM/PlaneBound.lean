import HardyGM.PlaneTile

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

open BareRate
variable {Shat : Type} [TopologicalSpace Shat]

theorem gain (F : Fare) (L : Envelope) (x : LargeCore p) :
    article F L x+5 ≤ Core.factor (fee F) (peak x)*L (peak x) := by
  unfold article Core.factor
  change _ ≤ ((readFee F).gain (6*Core.size (fee F) (peak x))+5)*9*L (peak x)
  rw [Nat.mul_assoc _ 9,Nat.add_mul]
  have := L.pos (peak x)
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 5 (by omega)) _

theorem branch (page : FullPage true 2 G) (cap : IsCappedSurface Globe Shat)
    (b : 2 ≤ n) (g : difficulty Shat ≤ n) (v : Mosaic.border.V.ncard ≤ n)
    (p : ℕ) : Flex.Branch p GMT.planar (fee (G n)) := by
  intro j l P Y M L a
  let F := fee (G n)
  have r := Core.ready F l M
  have k : apex ≤ (Core.lane F).step 2 :=
    (Core.lane F).monotone (Nat.zero_le _)
  have t : Nat.card (Bool × Spin) ≤ Core.seed F := by
    have g : j+((readFee (G n)).margin+tags) ≤ (Core.lane F).top := r.room
    have h := r.start
    change tags ≤ _
    omega
  have z : Posted (Core.lane F) (Core.seed F) ((active Y).subset GMT.planar)
      (Records relates peak) M (2+(readFee (G n)).steps+1)
      (fun x => article (G n) L x+5) :=
    Posted.cover r.seen ((Nat.le_add_right ..).trans r.room) t (tile page cap b g v rfl r l k a) (by
      intro s x u
      obtain ⟨k,e⟩ := Restored.plan u.2
      exact ⟨k,u.1,e⟩)
  have u := (Core.lane F).before (2+F.steps)
  exact (z.enlarge u.le le_rfl).rename id (fun _ _ h => h)
    (fun _ _ _ => gain _ _ _) (fun _ _ _ _ _ => id)

theorem fixed : ∃ F : Fare, ∀ p, Flex.Branch p GMT.planar F := by
  obtain ⟨G,u,page⟩ := static_bound 2
  obtain ⟨T,_,⟨cap⟩⟩ := exists_cappedSurface _ Globe Mosaic.surface connected rfl
  let n := 2+difficulty T+Mosaic.border.V.ncard
  exact ⟨_,branch (n := n) page cap (by unfold n;omega) (by unfold n;omega)
    (by unfold n;omega)⟩

theorem rate : Flex.PlaneRate := by
  obtain ⟨F,h⟩ := fixed
  exact ⟨_,Costs.Uniform.fixed F,fun p _ => h p⟩

end Plane
#print axioms Plane.rate

end
end SCG.Hardy
