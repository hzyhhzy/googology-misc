import HardyGM.Reindex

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

open Costs
namespace Costs
variable {u₀ : Credit} {I J : Type} {D : Family P I} {time z L : I → ℕ}
  {C C' : Roster P A} {V : Roster P B} {F G : Fare}
  {w : Lane} {X : I → A} {Y : J → B}


structure FitsFee (F G : Fare) : Prop where
  margin : F.margin ≤ G.margin
  steps : F.steps ≤ G.steps
  initial : ∀ n, F.initial n ≤ G.initial n
  gain : ∀ n, F.gain n ≤ G.gain n

theorem FitsFee.refl (F : Fare) : FitsFee F F :=
  ⟨le_rfl,le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩

theorem FitsFee.trans {U : Fare} (a : FitsFee F G) (b : FitsFee G U) : FitsFee F U :=
  ⟨a.margin.trans b.margin,a.steps.trans b.steps,
    fun n => (a.initial n).trans (b.initial n),fun n => (a.gain n).trans (b.gain n)⟩

theorem FitsFee.ready (a : FitsFee F G) (h : Ready G P M w c) : Ready F P M w c :=
  ⟨h.seen,(Nat.add_le_add_left a.margin _).trans h.room,h.start,(a.initial _).trans h.seed⟩

theorem Check.more (a : Check C R M u₀ F) (m : FitsFee F G) :
    Check C R M u₀ G := by
  intro k Q f I X D N w c i time L z b d t e
  have h := a f X D (m.ready b) d t
    ⟨e.on,e.pos,fun _ _ v => (m.initial _).trans (e.size _ _ v),e.clock⟩
  exact Posted.grow h (Nat.add_le_add_left m.steps _)
    (fun _ => Nat.mul_le_mul_right _ (m.gain _))

theorem Check.cover [Finite J] (cards : Nat.card J ≤ n)
    (B : J → Roster P A)
    (a : ∀ i, Check (B i) R M u₀ F)
    (r : ∀ t z L s x, (C.part t z L).on s x → ∃ i, ((B i).part t z L).on s x) :
    Check C R M u₀ (PaintCost.joinFee F n) := by
  intro k Q f I X D N w c i time L z b d t e
  let E (u : J) : Family Q I := {
    on s x := D.on s x ∧
      ((B u).part (time x) (z x) (L x)).on (f.atP s) (X x)
    grow h v := ⟨D.grow h v.1,((B u).part _ _ _).grow (f.mono h) v.2⟩ }
  have l : F.initial w.top+n ≤ c := b.seed
  have h : Ready F Q N w c := ⟨b.seen,b.room,b.start,by omega⟩
  have p : ∀ u, Posted w c (E u) (Records (fun x y => R (X x) (X y)) time)
      N (i+F.steps) (priceBy F z L) := fun u =>
    a u f X (E u) h d t ⟨fun _ _ v => v.2,e.pos,
      fun _ _ v => (Nat.le_add_right _ n).trans (e.size _ _ v.1),e.clock⟩
  have y := Posted.cover (D := D) b.seen ((Nat.le_add_right ..).trans b.room)
    (show Nat.card J ≤ c by omega) p (by
      intro s x v
      obtain ⟨u,h⟩ := r _ _ _ _ _ (e.on s x v)
      exact ⟨u,v,h⟩)
  rw [show i+(PaintCost.joinFee F n).steps = i+F.steps+1 from (Nat.add_assoc _ _ _).symm]
  refine Posted.grow y le_rfl ?_
  intro x
  change F.gain (z x)*L x+5 ≤ (F.gain (z x)+5)*L x
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (e.pos x)) _

theorem Check.split {D : Roster P A} (a : Check C R M u₀ F) (b : Check C' R M u₀ G)
    (p : ∀ t z L s x, (D.part t z L).on s x →
      (C.part t z L).on s x ∨ (C'.part t z L).on s x) :
    Check D R M u₀ (choice F G) := by
  intro k Q f I X D N w c i time L z h d m e
  let E (U : Roster P A) : Family Q I := {
    on s x := D.on s x ∧
      (U.part (time x) (z x) (L x)).on (f.atP s) (X x)
    grow h v := ⟨D.grow h v.1,(U.part _ _ _).grow (f.mono h) v.2⟩ }
  have h₁ := a f X (E C) (left_ready h) d m ⟨fun _ _ v => v.2,e.pos,
    fun _ _ v => (le_max_left ..).trans (e.size _ _ v.1),e.clock⟩
  have h₂ := b f X (E C') (right_ready h) d m ⟨fun _ _ v => v.2,e.pos,
    fun _ _ v => (le_max_right ..).trans (e.size _ _ v.1),e.clock⟩
  refine alternatives h h₁ h₂ ?_ e.pos
  exact fun _ _ v => Or.imp (fun u => ⟨v,u⟩) (fun u => ⟨v,u⟩) (p _ _ _ _ _ (e.on _ _ v))

end Costs
#print axioms Costs.Check.more
#print axioms Costs.Check.cover
#print axioms Costs.Check.split
end
end SCG.Hardy
