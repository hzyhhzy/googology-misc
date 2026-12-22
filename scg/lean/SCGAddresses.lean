import SCGShell

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {X : Type} {D : Graph X} {a : X → V} {b : X → W} {s : Set X}
  {k : ℕ}

def Spaced (δ : X → X → ℕ) (k : ℕ) (s : Set X) :=
  ∀ x ∈ s, ∀ y ∈ s, δ x y ≤ 2*k → x = y

theorem Spaced.rigid {δ : X → X → ℕ} {F E : Set X} (u : Spaced δ k F) (v : Spaced δ k E)
    (apart : Disjoint F E) {σ : X → X} (bij : Function.Bijective σ)
    (near : ∀ x, δ x (σ x) ≤ 2*k) (allowed : ∀ x, x ≠ σ x → x ∈ F ∨ σ x ∈ E) :
    ∀ x, x = σ x := by
  have bad (x : X) (n : x ≠ σ x) : x ∈ F := by
    refine (allowed x n).resolve_right ?_
    intro h
    have ne : σ x ≠ σ (σ x) := fun w => n (bij.1 w)
    have p := (allowed _ ne).resolve_left (fun m => Set.disjoint_left.mp apart m h)
    exact ne (v _ h _ p (near _))
  intro x
  by_contra t
  obtain ⟨z,rfl⟩ := bij.2 x
  have l : z ≠ σ z := fun e => t (congrArg σ e)
  exact l (u _ (bad _ l) _ (bad _ t) (near _))

theorem mass.image_le [Fintype X] [Fintype W] (b : X → W) (s : Set X) :
    mass (b '' s) ≤ mass s := by
  apply le_trans _ (card_image_le (s := univ.filter (· ∈ s)) (f := b))
  apply mass.finite
  rintro _ ⟨x,h,rfl⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

variable [Fintype W] [Fintype X] {δ : X → X → ℕ} {F E : Set X}

theorem defect_bound (m : Function.Injective (f ∘ a))
    (allowed : ∀ x y, f (a x) = b y → x ≠ y → x ∈ F ∨ y ∈ E) :
    mass (Defect f a b) ≤ mass ((f ∘ a) ⁻¹' Set.range b)ᶜ + (mass F + mass E) := by
  let U := ((f ∘ a) ⁻¹' Set.range b)ᶜ
  let T := (f ∘ a) ⁻¹' (b '' E)
  have c : Defect f a b ⊆ U ∪ (F ∪ T) := by
    intro x h
    by_cases y : f (a x) ∈ Set.range b
    · obtain ⟨z,e⟩ := y
      have l := allowed x z e.symm (by rintro rfl; exact h e.symm)
      exact Or.inr (l.imp_right fun p => ⟨z,p,e⟩)
    exact Or.inl y
  exact (mass.mono c).trans ((mass.union _ _).trans (Nat.add_le_add_left
    ((mass.union _ _).trans (Nat.add_le_add_left ((mass.pull _ m _).trans
      (mass.image_le _ _)) _)) _))

/-- Addresses are required only at the ordinary vertices. F are free
positions in the source and E are payload positions in the target. -/
theorem Shells.fixed [Fintype V] (u : Shells D k δ) (g : View D G a) (h : View D H b)
    (m : Routing G H f) (link : G.Linked 3)
    (n : k < Fintype.card X) (v : mass ((f ∘ a) ⁻¹' Set.range b)ᶜ + (mass F + mass E) ≤ k)
    (free : Spaced δ k F) (pay : Spaced δ k E) (apart : Disjoint F E)
    (allowed : ∀ x y, f (a x) = b y → x ≠ y → x ∈ F ∨ y ∈ E) :
    ∀ x, f (a x) = b x := by
  have l := (defect_bound (m.inj.comp g.inj) allowed).trans v
  obtain ⟨σ,j,q,t⟩ := u.localize g h m link n l
  have e := free.rigid pay apart j t (fun x => allowed _ _ (q x))
  exact fun x => (q x).trans (congrArg b (e x).symm)

#print axioms Shells.fixed

end
end SCG.Graph
