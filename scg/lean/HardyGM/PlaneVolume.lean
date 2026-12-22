import HardyGM.BarePage
import HardyGM.FlexBranch
import HardyGM.ThinVolume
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

theorem vertices (x : LargeCore p) :
    Nat.card (Option x.index) ≤ peak x+1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_option]
  exact Nat.succ_le_succ (by simpa only [LargeCore.index,Fintype.card_fin,peak] using
    (SocketCode.plan_size x.parent x.plan))

theorem darts (x : LargeCore p) : Nat.card (Dart (Option x.index)) ≤ (peak x+1)*3 := by
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (vertices x) (by simp [Slot])

theorem size (F : Fare) (x : LargeCore p) (m : Mosaic x.graph) (σ : Option x.index → Spin) :
    sizeAt (6*Core.size F (peak x)) (portrait x m σ) := by
  have u : m.nodes.ncard ≤ (peak x+1)*3 := (Core.range_le m.pt).trans (darts x)
  have v : m.E.ncard ≤ (peak x+1)+(peak x+1)*3 :=
    (ncard_union_le ..).trans (Nat.add_le_add ((Core.range_le m.tri).trans (vertices x))
      ((Core.range_le m.bar).trans (darts x)))
  have e : (m.slim σ).E.ncard ≤ 4*m.E.ncard := by
    rw [m.pieces_slim,←m.edge_set σ]
    exact ThinVolume.pieces_count ..
  change m.nodes.ncard ≤ 6*Core.size F (peak x) ∧ (m.slim σ).E.ncard ≤ 6*Core.size F (peak x)
  unfold Core.size
  omega

theorem clock (F : Fare) :
    OrderedSize (peak (p := p)) (fun x => 6*Core.size F (peak x)) := by
  refine ⟨?_,fun t => 6*Core.size F t,?_,?_,fun _ => rfl⟩
  · intro x
    have b : x.plan.n ≤ peak x := SocketCode.plan_size x.parent x.plan
    have := x.many
    omega
  · intro t u e
    dsimp only [Core.size]
    omega
  intro t
  dsimp only [Core.size]
  omega

end Plane
#print axioms Plane.size

end
end SCG.Hardy
