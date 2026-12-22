import GM.Paid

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


variable {I M : Type} [Finite I] {C : I → Type} {U : ∀ i, Family P (C i)}
  {T : ∀ i, C i → C i → Prop}

def Family.pi (U : ∀ i, Family P (C i)) : Family P (∀ i, C i) :=
  ⟨fun s x => ∀ i, (U i).on s (x i),fun e h i => (U i).grow e (h i)⟩

def each (T : ∀ i, C i → C i → Prop) (a b : ∀ i, C i) := ∀ i, T i (a i) (b i)

theorem Paid.pi (v : Visible b0 P) (g : ∀ i, Paid b0 (U i) (T i)) :
    Paid b0 (Family.pi U) (each T) := by
  let _ := Fintype.ofFinite I
  refine (Paid.sigma v g).bag (fun _ => I) (fun x i => ⟨i,x i⟩)
    (fun _ _ h i => h i) ?_
  intro _ a b _ _ f _ r i
  have p : i = f i := by
    have h := r i
    exact (show ∀ x y, samePart T x y → x.1 = y.1 from by rintro _ _ ⟨e⟩; rfl) _ _ h
  have h : samePart T ⟨i,a i⟩ ⟨f i,b (f i)⟩ := r i
  rw [← p] at h
  cases h
  assumption

theorem Paid.cover (v : Visible b0 P) (V : I → Family P A)
    (g : ∀ i, Paid b0 (V i) R) (p : ∀ s x, D.on s x → ∃ i, (V i).on s x) : Paid b0 D R := by
  refine (Paid.sigma (C := fun _ : I => A) (U := V) (T := fun _ => R) v g).represent
    (fun x z => x = z.2) ?_ ?_
  · intro s x d
    obtain ⟨i,h⟩ := p s x d
    exact ⟨⟨i,x⟩,h,rfl⟩
  rintro _ _ _ _ rfl rfl e
  cases e
  assumption

theorem Paid.tile (v : Visible b0 P) (V : A → I → Prop)
    (g : ∀ i, Paid b0 (D.subset (fun x => V x i)) R)
    (p : ∀ s x, D.on s x → ∃ i, V x i) : Paid b0 D R := by
  refine Paid.cover v (fun i => D.subset (fun x => V x i)) g ?_
  intro s x d
  obtain ⟨i,h⟩ := p s x d
  exact ⟨i,d,h⟩

theorem Paid.fromCut (p : A → Prop)
    (h : Paid b0 (D.cut p) (onCut R p)) (e : ∀ s x, D.on s x → p x) : Paid b0 D R := by
  refine h.represent (fun x z => x = z.1) (fun s x m => ⟨⟨x,e _ _ m⟩,m,rfl⟩) ?_
  rintro _ _ _ _ rfl rfl a
  exact a

#print axioms Paid.pi
#print axioms Paid.cover

end
end SCG.Upper
