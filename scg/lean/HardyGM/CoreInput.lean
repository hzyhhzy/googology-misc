import HardyGM.InkBudget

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Core
variable {p : ℕ} {Y : Family P (CutNode p)} {L : Envelope}
  {w : Lane} {F : Costs.Fare} {x : LargeCore p}


open Costs LargeCore
variable {θ : ℕ} {U : Motion (Ink p)}


def origin (Y : Family P (CutNode p)) (M : P.Pt → ℕ) (L : Envelope) : Origin P (Ink p) where
  funds := M
  base := L
  allowed s t x := (labels Y).on s (t,x)

def top (F : Fare) := 3+F.margin
def lane (F : Fare) : Lane := ⟨apex,apex_large,top F⟩
def seed (F : Fare) := max (top F+3) (F.initial (top F))
def size (F : Fare) (t : ℕ) := F.initial (top F)+(t+1)*3
def tier (F : Fare) := top F+4
def start (F : Fare) := (lane F).setup (seed F) (2+F.steps)
def factor (F : Fare) (t : ℕ) := F.gain (size F t)*9

theorem ready (F : Fare) (l : j ≤ 3) (M : P.Pt → ℕ) : Ready F P M (lane F) (seed F) := by
  have b : 3 ≤ seed F := (Nat.le_add_left ..).trans (le_max_left ..)
  refine ⟨⟨Visible.high _,fun s => ?_⟩,Nat.add_le_add_right l _,le_max_left ..,le_max_right ..⟩
  exact (show SCG.Hardy.Short 3 apex from Named.top.more (by decide)).more
    (b.trans (Nat.le_add_left ..))

theorem input (F : Fare) (l : j ≤ 3)
    (a : Rooted Y CutNode.rel M (chargeAt CutNode.size L)) :
    Budgeted (lane F) (seed F) patch (active Y) M 2 (labels Y) (price L)
      (F.initial (lane F).top) peak (fun x => 9*L (peak x)) (size F ∘ peak) := by
  have r := ready F l M
  refine ⟨charge r.seen ((Nat.le_add_right ..).trans r.room)
      (show 1 ≤ seed F from (by have := r.start; omega)) a,?_,fun x => Nat.mul_pos
      (by decide) (L.pos _),?_⟩
  · exact fun _ _ d e _ => ⟨uses d e,le_rfl⟩
  intro s x _
  obtain ⟨u,b⟩ := cardinal x
  exact ⟨Nat.le_add_right ..,u.trans (Nat.le_add_left ..),
    (b.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))).trans (Nat.le_add_left ..)⟩

theorem carried (Y : Family P (CutNode p)) (M : P.Pt → ℕ) (L : Envelope) (F : Fare) :
    Carried (origin Y M L) (OrderIso.refl (Ink p)).toOrderEmbedding patch (active Y)
      M peak (fun x => 9*L (peak x)) (size F ∘ peak) := by
  refine ⟨fun _ => le_rfl,⟨?_,size F,?_,?_,fun _ => rfl⟩,?_,?_⟩
  · intro x
    have b : x.plan.n ≤ peak x := SocketCode.plan_size x.parent x.plan
    have := x.many
    omega
  · exact fun _ _ l => Nat.add_le_add_left (Nat.mul_le_mul_right 3 (Nat.succ_le_succ l)) _
  · intro t
    unfold size
    omega
  · exact fun _ _ _ => Nat.le_mul_of_pos_left _ (by decide)
  intro s x d e _ y h
  have k : (patch x).φ e = y := h
  rw [← k]
  exact uses d e

end Core
#print axioms Core.input
#print axioms Core.carried
end
end SCG.Hardy
