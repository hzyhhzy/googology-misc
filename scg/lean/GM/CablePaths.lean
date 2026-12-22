import GM.LegalEnds

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
namespace Link
variable {L : Slot → Set V} {d e : Dart V} {α : Type} {F : Dart V → α}
  {l : Link G v r σ L} {m : α}

omit [Fintype V] in
theorem internal (l : Link G v r σ L) (u : N G v i ∈ L i) (z : N G r (σ i) ∈ L i)
    (w : Edges G F) (h : m ∈ l.wires F i) :
    ∃ d, d.1 ∈ L i ∧ l.used i d ∧ F d = m := by
  obtain ⟨d,a,rfl⟩ := h
  rcases a.1 with rfl|rfl|t
  · exact ⟨_,u,reverse a,w.flip _⟩
  · exact ⟨_,z,reverse a,w.flip _⟩
  exact ⟨d,t,a,rfl⟩

theorem joined (l : Link G v r σ L) (g : Sound G) (w : Edges G F)
    {R : α → α → Prop} (c : ∀ x ∈ L i, ∀ j k, R (F (x,j)) (F (x,k))) :
    Joined R (l.wires F i) := by
  rcases (l.each i).route with ⟨h,_,u⟩|⟨h,z,b⟩
  · have e : l.wires F i = {F (v,i)} := by
      ext m
      constructor
      · rintro ⟨d,a,rfl⟩
        rcases a.1 with rfl|rfl|k
        · rfl
        · exact w.same.mpr (Or.inr (l.direct g i h).symm)
        exact (notMem_empty _ (u ▸ k)).elim
      rintro (rfl : m = _)
      exact ⟨_,(l.ends g i).1,rfl⟩
    rw [e]
    exact Joined.single _
  refine ⟨⟨_,_,(l.ends g i).1,rfl⟩,?_⟩
  intro P step a m p d n
  obtain ⟨⟨x,j⟩,hx,k,rfl⟩ := l.internal h z w m
  obtain ⟨⟨y,t⟩,hy,f,rfl⟩ := l.internal h z w n
  let Q (x : V) := ∀ j, l.used i (x,j) → P (F (x,j))
  have prop : ∀ x ∈ L i, ∀ j, l.used i (x,j) → P (F (x,j)) → Q x :=
    fun x hx j a b k d => step _ ⟨_,a,rfl⟩ _ ⟨_,d,rfl⟩ (c _ hx j k) b
  refine b.go Q ?_ x hx (prop x hx j k p) y hy t f
  rintro x h y u ⟨k,rfl⟩ r
  have j : l.used i (x,k) := ⟨Or.inr (Or.inr h),Or.inr (Or.inr u)⟩
  exact prop _ u (G.mate (x,k)).2 (reverse j) (by rw [Prod.eta,w.flip];exact r k j)

/- For later use with a geometric realization, a node incident to
a chosen wire is either internal or one of the specified ends. -/
omit [Fintype V] in
theorem incident (l : Link G v r σ L) (w : Edges G F) (a : F d ∈ l.wires F i) :
    d = (v,i) ∨ d = (r,σ i) ∨ d.1 ∈ L i :=
  ((l.test w).mp a).1

#print axioms joined

end Link

end Cubic

end
end SCG.GMT
