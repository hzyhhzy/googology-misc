import GM.MeterMap
import GM.SurfaceCost

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {b0 : Charge}


theorem Meter.drop_same (m : Meter D R a) (h : D.on s x) (u : ∀ t, P.ext s t)
    {E : Family P A} (l : ∀ t y, E.on t y → D.on t y ∧ ¬R x y) :
    ∃ b < a, Nonempty (Meter E R b) := by
  let f : Base (future s) P := {
    atP := fun t => ⟨t,u t⟩
    le := le_rfl
    mono := fun e => e
    names := fun _ => Set.Subset.refl _ }
  exact ⟨_,m.drop h,⟨((m.next h).pull f).weak l⟩⟩

variable {I J : Type} [Finite J] {U : I → Family P A} {T : I → A → A → Prop}

def byLabel (D : Family P A) (R : A → A → Prop) (u : Option A) :=
  D.subset (fun y => ∀ x, u = some x → ¬R x y)

theorem Slots.split_side (L : Slots P I) (pay : ∀ i, Meter (U i) (T i) (L.cost i))
    (i : I) (f : J → I) (u : ∀ t, P.ext s t)
    (inj : ∀ x y, f x = f y → f x ≠ i → x = y)
    (lab : J → Option A)
    (drops : ∀ t, f t = i → ∃ z, (U (f t)).on s z ∧ lab t = some z) :
    ∃ M : Slots P J, M.value < L.value ∧
      ∀ t, Nonempty (Meter (byLabel (U (f t)) (T (f t)) (lab t)) (T (f t)) (M.cost t)) := by
  have q : ∀ t, ∃ a, (f t ≠ i → a = L.cost (f t)) ∧ (f t = i → a < L.cost i) ∧
      Nonempty (Meter (byLabel (U (f t)) (T (f t)) (lab t)) (T (f t)) a) := by
    intro t
    by_cases h : f t = i
    · obtain ⟨z,m,w⟩ := drops t h
      obtain ⟨b,r,e⟩ := (pay (f t)).drop_same m u
        (E := byLabel (U (f t)) (T (f t)) (lab t)) (fun _ _ k => ⟨k.1,k.2 z w⟩)
      exact ⟨b,fun l => (l h).elim,fun _ => h ▸ r,e⟩
    exact ⟨_,fun _ => rfl,fun e => (h e).elim,⟨(pay (f t)).weak (fun _ _ k => k.1)⟩⟩
  choose b z w k using q
  obtain ⟨M,v,e⟩ := L.shrink i f inj b z w (fun t _ => (k t).some.ctrl)
  exact ⟨M,v,fun t => (e t).symm ▸ k t⟩

#print axioms Slots.split_side

end
end SCG.Upper
