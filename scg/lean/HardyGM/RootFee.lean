import HardyGM.Marker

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
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Roster P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


variable {F G : Fare} {orig : Origin P Ω}
  {ι : Ω ↪o Φ} {W : Family P (Stamped Φ)} {rate : Stamped Φ → ℕ}
  {E : I → Expanded ι α β}

theorem Price.rooted (p : Price orig U C cond F) : Price orig U C.rooted cond (detach F) := by
  intro _ Q f Φ _ ι V cv v hz I H D N w c i W rate time L z h act a src e
  let J := {x : I × PartialPatchwork Ω α β × PartialPatchwork Ω α β //
    IsRooting x.2.1 x.2.2 ∧ IsCompletion ι x.2.2 (H x.1)}
  let X := fun y : J => y.val.2.1
  let X' := fun y : J => y.val.2.2
  let k := fun y : J => y.val.1
  let R := H ∘ k
  let Y : Family Q J := {
    on s y := D.on s (k y) ∧ (C.part (time (k y)) (z (k y)) (L (k y))).on (f.atP s) (X y)
    grow g u := ⟨D.grow g u.1,(C.part _ _ _).grow (f.mono g) u.2⟩ }
  obtain ⟨R',comp,b,d,bk⟩ := detached V X X' R
    (fun y => y.property.1) (fun y => y.property.2)
  have h' : Ready F Q N w c := ⟨h.seen,h.room,h.start,h.seed⟩
  have a' : Budgeted w c R Y N i W rate (F.initial w.top) (time ∘ k) (L ∘ k) (z ∘ k) :=
    picked a (fun _ _ h => h.1) (fun _ => rfl)
  have tq : cond → WellQuasiOrderedLE (TagΩ Φ) :=
    fun u => wellQuasiOrderedLE_disjointUnion (hz u) Finite.to_wellQuasiOrderedLE
  have main := p f (ι.trans (DisjointUnionQuasiOrder.inlEmb Φ PUnit.{1})) (V.plus PUnit.{1})
    (cv.plus _) (v.trans (V.incl _)) tq R' Y h' (act.up (by omega)) (marker h' a' b d)
    ((src.pick (Y := Y) (p := k) (R' := R) (fun _ _ h => h.1) (fun _ => rfl)).marker d)
    (fun _ y u => ⟨X y,C.more (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)) u.2,comp y⟩)
  rw [show i+(detach F).steps = i+2+F.steps from (Nat.add_assoc i 2 F.steps).symm]
  refine projects (R' := R) (p := k) (fun _ => rfl) (Y := Y) ?_ ?_
  · intro s x u
    obtain ⟨B,⟨A,g,t⟩,d⟩ := e s x u
    exact ⟨⟨(x,A,B),t,d⟩,⟨u,g⟩,rfl⟩
  exact main.rename id (fun _ _ t => t)
    (fun _ y _ => (Nat.mul_assoc (F.gain (z (k y)+1)) 9 (L (k y))).ge)
    (fun _ x y _ _ r => Or.imp (bk x y) id r)

end Costs
#print axioms Costs.Price.rooted
end
end SCG.Hardy
