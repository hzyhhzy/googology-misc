import SCGConnected

namespace SCG
noncomputable section

variable {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t : Set W} {e : V → W}

theorem Joined.pull (h : Joined S s) (i : Function.Injective e) (a : s ⊆ Set.range e)
    (p : ∀ x y, S (e x) (e y) → R x y) : Joined R (e ⁻¹' s) := by
  obtain ⟨w,b⟩ := h.some
  obtain ⟨x,rfl⟩ := a b
  refine ⟨⟨x,b⟩,?_⟩
  intro P j u g k v d
  have r := h.go (fun w => ∃ z, e z = w ∧ P z) ?_ (e u) g ⟨_,rfl,k⟩ (e v) d
  · obtain ⟨z,l,f⟩ := r
    exact i l ▸ f
  · rintro _ m y n r ⟨z,rfl,l⟩
    obtain ⟨t,rfl⟩ := a n
    exact ⟨_,rfl,j _ m _ n (p _ _ r) l⟩

theorem Touches.pull (h : Touches S s t) (i : Function.Injective e) (a : s ⊆ Set.range e)
    (b : t ⊆ Set.range e) (p : ∀ x y, S (e x) (e y) → R x y) :
    Touches R (e ⁻¹' s) (e ⁻¹' t) := by
  obtain ⟨x,hx,y,hy,l⟩ := h
  obtain ⟨u,rfl⟩ := a hx
  obtain ⟨v,rfl⟩ := b hy
  exact ⟨_,hx,_,hy,l.imp (@i u v) (p _ _)⟩

theorem Joined.of_reach (t : Set V) (a : t.Nonempty)
    (h : ∀ x ∈ t, ∀ y ∈ t, Relation.ReflTransGen R x y)
    (k : ∀ x y, R x y → y ∈ t) : Joined R t := by
  refine ⟨a,?_⟩
  intro P f x hx u y hy
  have w := h x hx y hy
  clear hy
  induction w with
  | refl => exact u
  | tail r e ih =>
    apply f _ _ _ (k _ _ e) e ih
    cases r with
    | refl => exact hx
    | tail _ n => exact k _ _ n

#print axioms Joined.pull
#print axioms Joined.of_reach

end
end SCG
