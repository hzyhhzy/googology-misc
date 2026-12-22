import HardyClassify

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

def tagNum (J : Type) [Finite J] := @Fintype.card J (Fintype.ofFinite J)

/-- At most four labels and one finite tag. -/
theorem AtStage.tagged {I J : Type} [Fintype I] [Finite J]
    (dim : j ≤ b.limit) (n : Fintype.card I ≤ 4) (small : 4 ≤ b.tags)
    (tags : tagNum J ≤ b.tags) (w : AtStage E S M b i g) (tag : A → J) (leg : A → I → B)
    (mem : ∀ s x, D.on s x → ∀ i, E.on s (leg x i))
    (pos : ∀ x, 0 < f x)
    (price : ∀ s x, D.on s x → ∀ i, g (leg x i) ≤ f x)
    (reflect : ∀ s x y, D.on s x → D.on s y → tag x = tag y →
      (∀ i, S (leg x i) (leg y i)) → R x y) :
    AtStage D R M b (i+6) (fun x => 10000*f x) := by
  letI := Fintype.ofFinite J
  change Fintype.card J ≤ b.tags at tags
  let F : Family P (I × B) := (allOf P I).pair E
  let c := prodPrice (fun _ : I => 4) g
  have z : AtStage F (both Eq S) M b (i+2) c :=
    AtStage.product dim (AtStage.finite dim (n.trans small) _ _ _ (fun _ => rfl))
      (AtStage.later w (Nat.le_succ _))
  let U : Family P (I → B) := ⟨fun s a => ∀ i, E.on s (a i),fun e h i => E.grow e (h i)⟩
  let cost := fun a : I → B => wordPrice c (Upper.pack (fun i => (i,a i)))
  have a : AtStage U (fun a b => ∀ i, S (a i) (b i)) M b (i+5) cost := by
    refine AtStage.bag dim z (fun _ => I) (fun a i => (i,a i))
      (fun _ _ h i => ⟨trivial,h i⟩) (fun _ _ _ => le_rfl) ?_
    intro s a b _ _ f _ r i
    obtain ⟨d,g⟩ := r i
    change S (a i) (b (f i)) at g
    rw [← (show i = f i from d)] at g
    exact g
  have v := AtStage.finite (i := i+4) dim tags (allOf P J) Eq M (fun _ => rfl)
  apply (AtStage.product dim v a).rename (fun x => (tag x,leg x))
  · exact fun s x a => ⟨trivial,mem s x a⟩
  · intro s x h
    have bound : cost (leg x) ≤ 3^4*(max 4 (f x)+8+3*4+21) := by
      apply bag_weight n
      exact fun l => Nat.add_le_add_right (max_le_max le_rfl (price s x h l)) _
    change max 4 (cost (leg x))+8 ≤ 10000*f x
    have p := pos x
    omega
  exact fun s x y a b d => reflect s x y a b d.1 d.2

#print axioms AtStage.tagged

end
end SCG.Hardy
