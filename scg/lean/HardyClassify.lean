import HardyRelative
import SCGClassify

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

variable {T : Layers A} {p K i : ℕ} {b : Allowance} {L : Envelope}
  {U W Y Z : Family Q A} {N : Q.Pt → ℕ}

namespace AtStage

theorem bag (dim : j ≤ b.limit) (k : AtStage E S M b i g) (I : A → Type)
    [∀ x, Fintype (I x)] (label : ∀ x, I x → B)
    (on : ∀ s x, D.on s x → ∀ i, E.on s (label x i))
    (price : ∀ s x, D.on s x → wordPrice g (Upper.pack (label x)) ≤ f x)
    (refl : ∀ s x y, D.on s x → D.on s y → ∀ f : I x → I y, Function.Injective f →
      (∀ i, S (label x i) (label y (f i))) → R x y) :
    AtStage D R M b (i+1+1+1) f := by
  have l0 := b.next i
  have l1 := b.next (i+1)
  have l2 := b.next (i+1+1)
  have s0 := b.pay i
  have s1 := b.pay (i+1)
  have s2 := b.pay (i+1+1)
  exact Tiered.join (Tiered.bag k I label on price refl) (by omega) (by omega)

theorem byClass {I : Type} [Fintype I] (dim : j ≤ b.limit) (size : Fintype.card I ≤ b.tags)
    (a : A → I) (h : ∀ t, AtStage (D.cut (fun x => a x = t)) (onCut R (fun x => a x = t))
      M b i (fun x => f x.val)) : AtStage D R M b (i+1) (fun x => f x+5) := by
  let C t := {x : A // a x = t}
  let g : A → Σ t, C t := fun x => ⟨a x,x,rfl⟩
  have proj : ∀ x y : (Σ t, C t), samePart (fun t => onCut R (fun z => a z = t)) x y →
      R x.2.val y.2.val := by
    rintro _ _ ⟨e⟩
    exact e
  have o := b.next i
  have t := b.pay i
  have w := Tiered.join (Tiered.sigma h) (show _ ≤ b.layer (i+1) by omega)
    (show _ ≤ b.setup (i+1) by omega)
  exact w.rename g (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => proj _ _ h)

theorem casesOf (dim : j ≤ b.limit) (a : A → Prop)
    (h : AtStage (D.cut a) (onCut R a) M b i (fun x => f x.val))
    (k : AtStage (D.cut (fun x => ¬ a x)) (onCut R (fun x => ¬ a x)) M b i (fun x => f x.val)) :
    AtStage D R M b (i+1) (fun x => f x+5) := by
  let g : A → (Subtype a ⊕ {x : A // ¬a x}) :=
    fun x => if e : a x then .inl ⟨x,e⟩ else .inr ⟨x,e⟩
  have o := b.next i
  have t := b.pay i
  have w := Tiered.join (Tiered.sum h k) (show _ ≤ b.layer (i+1) by omega)
    (show _ ≤ b.setup (i+1) by omega)
  apply w.rename g
  · intro s x d
    dsimp only [g]
    split <;> exact d
  · intro s x d
    dsimp only [g]
    split <;> exact le_rfl
  intro s x y _ _ e
  dsimp only [g] at e
  split at e <;> split at e <;> cases e <;> assumption

end AtStage

#print axioms AtStage.byClass
#print axioms AtStage.casesOf

end
end SCG.Hardy
