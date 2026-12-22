import SCGGoal
import SCGMinorTop
import SCGDrumClique

namespace SCG
noncomputable section
open scoped Classical
open IsWellFounded
variable {A B C : Type} {R : A → A → Prop} {S : B → B → Prop} {T : C → C → Prop}
  {α β γ : Ordinal.{0}} {x : A}

open Buchholz Graph

def singletonMinor (R : A → A → Prop) (f : A → B) (inj : Function.Injective f)
    (send : ∀ x y, R x y → Close S (f x) (f y)) : Minor R S where
  part x := {f x}
  connected x := Joined.single _
  apart := by
    intro i j x h k
    exact inj ((show x = f i from h).symm.trans k)
  edge i j h := ⟨_,rfl,_,rfl,send _ _ h⟩

def intoClique (R : A → A → Prop) : Minor R (Clique A) :=
  singletonMinor R id Function.injective_id (fun x y _ => em (x = y))

/-- The excluded-minor class is a genuine predicate on finite graphs. -/
def NoK (p : ℕ) (x : SimpleCode) :=
  ¬Nonempty (Minor (Clique (Fin p)) x.val.2.Adj)

abbrev Free (p : ℕ) := Subtype (NoK p)

def excluded (p : ℕ) : Free p → Free p → Prop :=
  fun x y => Nonempty (Minor x.val.val.2.Adj y.val.val.2.Adj)

theorem excluded_iff {p : ℕ} (x y : Free p) : excluded p x y ↔ simple x.val y.val :=
  x.val.property.top_iff_minor.symm

theorem avoids_clique {x y : SimpleCode} (h : ¬simple x y) : NoK x.val.1 y := by
  rintro ⟨m⟩
  exact h (x.property.top ((intoClique _).comp m))

theorem witness_clique (p : ℕ) :
    ∃ x : SimpleCode, ∀ y : SimpleCode, NoK p y → ¬ simple x y := by
  let d : Drum.Palette Unit :=
    ⟨1,fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,0,p+3,by omega⟩
  let f : Fin p → Fin d.M := fun i => ⟨i.val,by change i.val < p + 3; omega⟩
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun x : Fin d.M => x.val) e)
  let m : Minor (Clique (Fin p)) (Clique (Fin d.M)) :=
    singletonMinor _ f inj (fun _ _ l => Or.inr (inj.ne l))
  let H := d.control ()
  let x : SimpleCode := ⟨code H.star,H.simple_star.rename _⟩
  refine ⟨x,fun y n e => ?_⟩
  have g : H.Top y.val.2 := (show H.Top H.star from ⟨_,⟨H.lift⟩⟩).trans
    ((H.star.top_rename (Fintype.equivFin _)).trans e)
  obtain ⟨r⟩ := d.clash () g
  exact n ⟨m.comp r⟩

/-- The full target is equivalent to separate strict bounds for fixed p.
In particular the direction from right to left supplies well-foundedness. -/
theorem exact_iff_noK :
    Exact ↔ ∀ p : ℕ, ∃ β < candidate, Bounded (excluded p) β := by
  rw [exact_iff_exclusion]
  constructor
  · intro h p
    obtain ⟨x,hx⟩ := witness_clique p
    obtain ⟨β,l,b⟩ := h x
    exact ⟨β,l,b.reflect (fun y => ⟨y.val,hx _ y.property⟩)
      (fun y z e => (excluded_iff y z).mpr e)⟩
  · intro h x
    obtain ⟨β,l,b⟩ := h x.val.1
    exact ⟨β,l,b.reflect (fun y => ⟨y.val,avoids_clique y.property⟩)
      (fun _ _ e => (excluded_iff _ _).mp e)⟩

#print axioms witness_clique
#print axioms exact_iff_noK

end
end SCG
