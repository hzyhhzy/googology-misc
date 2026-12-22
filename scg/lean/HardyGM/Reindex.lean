import HardyGM.Bundle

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


def Roster.lift (V : Roster P B) (f : A → B) : Roster P A where
  all := ⟨fun s x => V.all.on s (f x),fun h v => V.all.grow h v⟩
  part t z L := ⟨fun s x => (V.part t z L).on s (f x),fun h v => (V.part t z L).grow h v⟩
  forget := fun x => V.forget x
  more := fun {_ _ _ _ _} v e {_ _} x => V.more v e x

theorem Check.represent (a : Check V S M u₀ F) (U : A → B → Prop)
    (get : ∀ t z L s x, (C.part t z L).on s x → ∃ y, (V.part t z L).on s y ∧ U x y)
    (back : ∀ x x' y y', U x y → U x' y' → S y y' → R x x') :
    Check C R M u₀ F := by
  intro k Q f I X D N w c i time L z b d m e
  let E : Family Q (I × B) := {
    on s p := D.on s p.1 ∧
      (V.part (time p.1) (z p.1) (L p.1)).on (f.atP s) p.2 ∧ U (X p.1) p.2
    grow h u := ⟨D.grow h u.1,(V.part _ _ _).grow (f.mono h) u.2.1,u.2.2⟩ }
  have r : Draw E Prod.snd (V.pull f) (F.initial w.top) (time ∘ Prod.fst)
      (L ∘ Prod.fst) (z ∘ Prod.fst) :=
    ⟨fun _ _ v => v.2.1,fun _ => e.pos _,fun _ _ v => e.size _ _ v.1,e.clock.pre Prod.fst⟩
  have h := a f _ E b d m r
  refine h.represent (fun x y => y.1 = x ∧ U (X x) y.2) ?_ ?_
  · intro s x v
    obtain ⟨y,p,u⟩ := get _ _ _ _ _ (e.on s x v)
    exact ⟨(x,y),⟨v,p,u⟩,⟨rfl,u⟩,le_rfl⟩
  rintro _ _ ⟨x,u⟩ ⟨y,v⟩ ⟨rfl,p⟩ ⟨rfl,q⟩ r
  exact Or.imp (back _ _ _ _ p q) id r

theorem Check.cut (p : A → Prop)
    (a : Check (C.lift (fun x : Subtype p => x.1)) (fun x y => R x.val y.val) M u₀ F) :
    Check (C.filter p) R M u₀ F := by
  exact Check.represent (C := C.filter p) (B := Subtype p) (V := C.lift (fun x : Subtype p => x.1))
    (R := R) (S := fun x y => R x.val y.val) a (fun x y => y.val = x) (fun _ _ _ _ x d => ⟨⟨x,d.2⟩,d.1,rfl⟩)
    (by rintro _ _ y z rfl rfl h;exact h)

theorem Check.empty (a : ∀ t z L s x, ¬ (C.part t z L).on s x) :
    Check C R M u₀ F := by
  intro k Q f I X D N w c i time L z b d m e
  exact Posted.empty (fun s x u => a _ _ _ _ _ (e.on s x u))

end Costs
#print axioms Costs.Check.cut
end
end SCG.Hardy
