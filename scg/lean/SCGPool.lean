import SCGFixed

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Frame

abbrev Pool {I : Type} (F : I → Frame j) := Σ i, (F i).Pt

inductive Across {I : Type} (F : I → Frame j) : Pool F → Pool F → Prop
  | same {i : I} {s s' : (F i).Pt} : (F i).ext s s' → Across F ⟨i,s⟩ ⟨i,s'⟩

variable {I : Type} (F : I → Frame j)

def pool : Frame j where
  Pt := Pool F
  ext := Across F
  refl r := .same ((F r.1).refl _)
  trans := by
    intro _ _ _ h k
    cases h with
    | @same i _ _ h =>
      cases k with
      | same k => exact .same ((F i).trans h k)
  names s := (F s.1).names s.2
  grow := by
    intro _ _ h
    cases h with | @same i _ _ h => exact (F i).grow h
  small := by intro s _ h; exact (F s.1).small h

def into (i : I) : Base (pool F) (F i) where
  atP s := ⟨i,s⟩
  le := le_rfl
  mono e := Across.same e
  names _ := Set.Subset.refl _

def project (P : Frame k) (l : k ≤ j) (f : ∀ i, Base P (F i)) : Base P (pool F) where
  atP s := (f s.1).atP s.2
  le := l
  mono := by
    intro s s' h
    cases h with | @same i _ _ h => exact (f i).mono h
  names s := (f s.1).names _

def family (Y : ∀ i, Family (F i) A) : Family (pool F) A where
  on s := (Y s.1).on s.2
  grow := by
    intro s s' x h
    cases h with | @same i _ _ h => exact (Y i).grow h

def gauge {Y : ∀ i, Family (F i) A} (g : ∀ i, Gauge (Y i) R γ) : Gauge (family F Y) R γ where
  val s := (g s.1).val s.2
  bound := by
    intro s _ h
    exact (g s.1).bound (s := s.2) ⟨h.bad,h.all⟩
  ctrl := by
    intro s _ h
    exact (g s.1).ctrl (s := s.2) ⟨h.bad,h.all⟩
  mono := by
    intro s s' l e h
    cases e with | @same i _ _ e => exact (g i).mono e ⟨h.bad,h.all⟩
  step := by
    intro s _ _ h
    exact (g s.1).step (s := s.2) ⟨h.bad,h.all⟩

end Frame

end
end SCG.Upper
