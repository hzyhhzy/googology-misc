import SCGBag
import SCGLayerInduction

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {I M : Type}

def Family.cut (D : Family P A) (p : A → Prop) : Family P (Subtype p) :=
  ⟨fun s x => D.on s x.val,fun e h => D.grow e h⟩

abbrev onCut (R : A → A → Prop) (p : A → Prop) : Subtype p → Subtype p → Prop :=
  fun x y => R x.val y.val

theorem Fixed.casesOnClass [Finite I] (f : A → I)
    (h : ∀ i, Fixed (D.cut (fun x => f x = i)) (onCut R (fun x => f x = i))) :
    Fixed D R := by
  let C i := {x : A // f x = i}
  let g : A → Σ i, C i := fun x => ⟨f x,x,rfl⟩
  have proj : ∀ x y : (Σ i, C i), samePart (fun i => onCut R (fun z => f z = i)) x y →
      R x.2.val y.2.val := by
    rintro _ _ ⟨e⟩
    exact e
  exact (Fixed.sigma h).rename (f := g) (fun _ _ h => h)
    (fun _ _ _ _ _ h => proj _ _ h)

theorem Fixed.casesOf (p : A → Prop)
    (h : Fixed (D.cut p) (onCut R p))
    (k : Fixed (D.cut (fun x => ¬p x)) (onCut R (fun x => ¬p x))) : Fixed D R := by
  let f : A → (Subtype p ⊕ {x : A // ¬p x}) :=
    fun x => if a : p x then .inl ⟨x,a⟩ else .inr ⟨x,a⟩
  apply (h.sum k).rename (f := f)
  · intro s x d
    dsimp only [f]
    split <;> exact d
  intro s x y _ _ e
  dsimp only [f] at e
  split at e <;> split at e <;> cases e <;> assumption

theorem Fixed.tagged [Finite I] [Finite M] (h : Fixed E S)
    (tag : A → M) (leg : A → I → B)
    (mem : ∀ s x, D.on s x → ∀ i, E.on s (leg x i))
    (reflect : ∀ s x y, D.on s x → D.on s y → tag x = tag y →
      (∀ i, S (leg x i) (leg y i)) → R x y) : Fixed D R := by
  letI := Fintype.ofFinite I
  let F : Family P (I × B) := (allOf P I).pair E
  have k : Fixed F (both Eq S) := (Fixed.finite _ Eq (fun _ => rfl)).product h
  let U : Family P (I → B) := ⟨fun s a => ∀ i, E.on s (a i),fun e h i => E.grow e (h i)⟩
  have t : Fixed U (fun a b => ∀ i, S (a i) (b i)) := by
    refine k.bag (fun _ => I) (fun a i => (i,a i)) (fun _ _ h i => ⟨trivial,h i⟩) ?_
    intro s a b _ _ f _ r i
    obtain ⟨d,g⟩ := r i
    change S (a i) (b (f i)) at g
    rw [← (show i = f i from d)] at g
    exact g
  exact ((Fixed.finite (allOf P M) Eq (fun _ => rfl)).product t).rename
    (f := fun x => (tag x,leg x)) (fun s x a => ⟨trivial,mem s x a⟩)
    (fun s x y a b d => reflect s x y a b d.1 d.2)

#print axioms Fixed.tagged

end
end SCG.Upper
