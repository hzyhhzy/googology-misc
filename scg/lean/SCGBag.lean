import SCGHigman

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

theorem Subword.matching {l m : List A} (h : Subword R l m) :
    ∃ f : Fin l.length → Fin m.length, Function.Injective f ∧ ∀ i, R (l.get i) (m.get (f i)) := by
  induction h with
  | nil m => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @skip l m y _ ih =>
    obtain ⟨f,a,b⟩ := ih
    exact ⟨fun i => (f i).succ,fun _ _ e => a (Fin.succ_injective _ e),b⟩
  | @cons l m x y e _ ih =>
    obtain ⟨f,a,b⟩ := ih
    let g : Fin (l.length+1) → Fin (m.length+1) := Fin.cases 0 (fun i => (f i).succ)
    refine ⟨g,?_,?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases <;> simp [g,a.eq_iff,Ne.symm (Fin.succ_ne_zero _)]
    intro i
    induction i using Fin.cases
    · exact e
    · next i => simpa [g] using b i

variable {I J : Type} [Fintype I] [Fintype J]

def pack (h : I → A) : List A := List.ofFn (fun i => h ((Fintype.equivFin I).symm i))

theorem pack_mem {h : I → A} (m : x ∈ pack h) : ∃ i, h i = x := by
  obtain ⟨i,k⟩ := List.mem_ofFn.mp m
  exact ⟨_,k⟩

theorem pack_equiv (h : I → A) : ∃ e : I ≃ Fin (pack h).length, ∀ i, (pack h).get (e i) = h i := by
  let d : Fintype.card I = (pack h).length := by simp [pack]
  refine ⟨(Fintype.equivFin I).trans (finCongr d),?_⟩
  intro i
  simp only [pack,List.get_eq_getElem,List.getElem_ofFn]
  exact congrArg h ((Fintype.equivFin I).symm_apply_apply i)

theorem pack_match {h : I → A} {k : J → A} (a : Subword R (pack h) (pack k)) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, R (h i) (k (f i)) := by
  obtain ⟨u,b,c⟩ := a.matching
  obtain ⟨e,g⟩ := pack_equiv h
  obtain ⟨p,q⟩ := pack_equiv k
  refine ⟨p.symm ∘ u ∘ e,p.symm.injective.comp (b.comp e.injective),fun i => ?_⟩
  rw [← g i,← q]
  simpa using c (e i)

theorem Fixed.bag (k : Fixed E S) (I : A → Type) [∀ x, Fintype (I x)]
    (label : ∀ x, I x → B)
    (on : ∀ s x, D.on s x → ∀ i, E.on s (label x i))
    (refl : ∀ s x y, D.on s x → D.on s y → ∀ f : I x → I y, Function.Injective f →
      (∀ i, S (label x i) (label y (f i))) → R x y) : Fixed D R := by
  refine k.words.rename (f := fun x => pack (label x)) ?_ ?_
  · intro s x h y m
    obtain ⟨i,rfl⟩ := pack_mem m
    exact on _ _ h i
  intro s x y a b h
  obtain ⟨f,u,p⟩ := pack_match h
  exact refl _ _ _ a b f u p

#print axioms Fixed.bag

end
end SCG.Upper
