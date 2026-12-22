import SCGInduction

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

def single : Frame 0 where
  Pt := PUnit
  ext _ _ := True
  refl _ := trivial
  trans := fun _ _ => trivial
  names _ := ∅
  grow _ := Set.Subset.refl _
  small e := e.elim

def allOf (P : Frame j) (A : Type) : Family P A := ⟨fun _ _ => True,fun _ e => e⟩

def clean (R : A → A → Prop) : List A → List A
  | [] => []
  | x::l => if Fresh R (clean R l) x then x :: clean R l else clean R l

theorem clean_sub (h : x ∈ clean R l) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [clean] at h
    split at h
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)
    exact List.mem_cons_of_mem _ (ih h)

theorem clean_live (P : Frame j) (s : P.Pt) (R : A → A → Prop) (l : List A) :
    Live (allOf P A) R s (clean R l) := by
  induction l with
  | nil => exact Live.nil _
  | cons x l ih =>
    rw [clean]
    split
    · next h => exact ih.cons trivial h
    exact ih

theorem Gauge.bounded (g : Gauge (allOf P A) R γ) (s : P.Pt) : Bounded R (g.val s []) := by
  refine ⟨g.val s ∘ clean R,?_,le_rfl⟩
  rintro l _ ⟨x,rfl,h⟩
  have e : Fresh R (clean R l) x := fun y v => h y (clean_sub v)
  simp only [Function.comp_apply,clean,if_pos e]
  exact g.step ((clean_live P s R l).cons trivial e)

theorem Fixed.strict (h : Fixed (allOf single A) R) : ∃ a < candidate, Bounded R a := by
  obtain ⟨n,⟨g⟩⟩ := h
  let z : single.Pt := PUnit.unit
  have h := Live.nil (D := allOf single A) (R := R) z
  have t := g.ctrl h ↑(0:ℕ) _ (budget_lt n) (by simp [single])
  exact ⟨_,t.lower (g.bound h),g.bounded z⟩

#print axioms Fixed.strict

end
end SCG.Upper
