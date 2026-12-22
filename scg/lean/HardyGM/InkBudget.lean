import HardyGM.TangleBounds
import HardyGM.Peaks
import GM.CoreTangles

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


def labels (Y : Family P (CutNode p)) : Family P (Stamped (Ink p)) where
  on s x := (Ink.available Y).on s x.2 ∧ ∀ y, x.2 = .marked y → y.size+1 ≤ x.1
  grow e u := ⟨(Ink.available Y).grow e u.1,u.2⟩

def price (L : Envelope) (u : Stamped (Ink p)) := 9*L u.1

def read (u : Stamped (Ink p)) : Unit ⊕ CutNode p :=
  match u.2 with
  | .root => .inl ()
  | .marked y => .inr y

theorem charge (v : Shown P M w.start c) (l : j ≤ w.top) (t : 1 ≤ c)
    (a : Rooted Y CutNode.rel M (chargeAt CutNode.size L)) :
    Posted w c (labels Y) (Stamped.rel (· ≤ ·)) M 2 (price L) := by
  have b := Posted.finite (i := 0) v l (show Fintype.card Unit ≤ c by simpa)
    (allOf P Unit) Eq (fun _ => rfl)
  refine (Posted.sum v l b (a.posted w c 1)).rename read ?_ ?_ ?_
  · rintro s ⟨n,(_|x)⟩ h
    · exact trivial
    exact h.1
  · rintro s ⟨n,(_|x)⟩ h
    · change 4+5 ≤ 9*L n
      have := L.pos n
      omega
    change L (x.size+1)+5 ≤ 9*L n
    have b : x.size+1 ≤ n := h.2 x rfl
    have := L.pos n
    have := L.mono b
    omega
  rintro s ⟨n,(_|x)⟩ ⟨m,(_|y)⟩ _ _ e
  · exact .inl trivial
  · cases e
  · cases e
  cases e with | right r => exact .inl r

theorem uses (a : (LargeCore.active Y).on s x) (e : Option ℕ) :
    (labels Y).on s (peak x,(patch x).φ e) := by
  refine ⟨told a _,?_⟩
  change ∀ y, (plate x).label (GMT.locate x.plan.n e) = Ink.marked y → _
  cases GMT.locate x.plan.n e with
  | none => intro y h;cases h
  | some i =>
    intro y h
    change Ink.marked (x.plan.child i) = Ink.marked y at h
    cases h
    exact (x.plan.edge i).1

theorem range_le {X Y : Type} [Finite X] (f : X → Y) : (Set.range f).ncard ≤ Nat.card X := by
  rw [← Set.image_univ,← Set.ncard_univ]
  exact Set.ncard_image_le

theorem cardinal (x : LargeCore p) :
    (patch x).G.vertexSet.ncard ≤ (peak x+1)*3 ∧ (patch x).G.edgeSet.ncard ≤ peak x+1 := by
  have h : x.plan.n ≤ peak x := SocketCode.plan_size x.parent x.plan
  let g := fun r : Option (Fin x.plan.n) × Slot => (plate x).socket r.1 r.2
  constructor
  · have u : (patch x).G.vertexSet ⊆ Set.range g := by
      rintro _ ⟨i,k,rfl⟩
      exact ⟨(i,k),rfl⟩
    refine ((Set.ncard_le_ncard u (Set.finite_range _)).trans
      (range_le (f := g))).trans ?_
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    exact Nat.mul_le_mul_right 3 (Nat.succ_le_succ h)
  refine (range_le (f := key (n := x.plan.n))).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]
  exact Nat.succ_le_succ h

end Core
#print axioms Core.cardinal
#print axioms Core.charge
end
end SCG.Hardy
