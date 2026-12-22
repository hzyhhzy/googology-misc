import SCGQueueEdit

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

open Queue

/-- A finite collection of restricted classes. Once a point is selected in
one class, its residual can be covered by finitely many smaller classes. -/
structure Cover (D : Family P A) (R : A → A → Prop) (γ : O) where
  Item : Type 1
  valid : P.Pt → Item → Prop
  accepts : Item → A → Prop
  key : Item → O
  bound : ∀ {s i}, valid s i → key i < κo (j+2)
  ctrl : ∀ {s i}, valid s i → Hull γ (P.names s) (key i)
  grow : ∀ {s s' i}, P.ext s s' → valid s i → valid s' i
  split : ∀ {s i x}, valid s i → D.on s x → accepts i x →
    ∃ L : List Item, (∀ i' ∈ L, valid s i' ∧ key i' < key i) ∧
      ∀ s', P.ext s s' → ∀ y, D.on s' y → accepts i y → ¬R x y → ∃ i' ∈ L, accepts i' y

namespace Cover

variable {g : Cover D R γ} {L M : List g.Item}

structure State (g : Cover D R γ) (s : P.Pt) (l : List A) (L : List g.Item) : Prop where
  sorted : Sorted g.key L
  valid : ∀ i ∈ L, g.valid s i
  covers : ∀ s', P.ext s s' → ∀ x, D.on s' x → Fresh R l x → ∃ i ∈ L, g.accepts i x

abbrev value (g : Cover D R γ) := score (j+2) g.key

theorem replace (h : g.State s l L) (e : P.ext s s') (d : D.on s' x) (f : Fresh R l x) :
    ∃ M, g.State s' (x::l) M ∧ g.value M < g.value L := by
  obtain ⟨i,v,a⟩ := h.covers s' e x d f
  obtain ⟨U,u,p⟩ := g.split (g.grow e (h.valid _ v)) d a
  obtain ⟨N,b,c,w⟩ := Queue.replace (g.bound (h.valid _ v)) (fun z i => (u z i).2) _ v h.sorted
  refine ⟨N,⟨c,?_,?_⟩,w⟩
  · intro z k
    exact (b.only z k).elim (fun m => (u z m).1) (fun m => g.grow e (h.valid z m))
  intro t a' y d' f'
  obtain ⟨r,m,h'⟩ := h.covers t (P.trans e a') y d' (fun _ q => f' _ (List.mem_cons_of_mem _ q))
  by_cases eq : r = i
  · subst r
    obtain ⟨z,k,u⟩ := p t a' y d' h' (f' x (List.mem_cons_self ..))
    exact ⟨z,b.add _ k,u⟩
  exact ⟨r,b.save _ m eq,h'⟩

theorem controlled (b : Λ ≤ γ) (v : ∀ i ∈ L, g.valid s i) :
    Hull γ (P.names s) (g.value L) := by
  induction L with
  | nil => exact Hull.zero
  | cons i L ih =>
    have g' := v i (List.mem_cons_self ..)
    have h := g.bound g'
    exact Hull.add ((g.ctrl g').psi (h.le.trans ((below_limit _).le.trans b)) (C.base h))
      (ih (fun _ m => v _ (List.mem_cons_of_mem _ m)))

theorem window (b : Λ ≤ γ) (u : Hull Λ ∅ γ) (h : g.State s l L) :
    Window γ j (P.names s) (γ + 1 + g.value L) := by
  have w := controlled b h.valid
  have k : γ < γ + 1 := Order.lt_succ _
  exact (Window.initial b u).move (score_bound fun _ m => g.bound (h.valid _ m))
    (w _ _ k fun m => C.base (P.small m)) (w.mono le_self_add (Set.Subset.refl _))

theorem small (b : Λ ≤ γ) (u : Hull Λ ∅ γ) {s : P.Pt} {l : List A} (L : List g.Item)
    (h : g.State s l L) : Small D R (fee γ j) s l (ψ j (γ + 1 + g.value L)) := by
  refine Small.mk (window b u h).bound ?_
  intro t x e d f
  obtain ⟨M,h',r⟩ := replace h e d f
  exact ⟨_,(window b u h').strict (add_lt_add_right r _),small b u M h'⟩
termination_by g.value L
decreasing_by exact r

theorem fixed (g : Cover D R (budget n)) (h : ∀ s, ∃ L : List g.Item,
    (∀ i ∈ L, g.valid s i) ∧
    ∀ s', P.ext s s' → ∀ x, D.on s' x → ∃ i ∈ L, g.accepts i x) : Fixed D R := by
  apply Fixed.of_ranked _ (fee_le n j)
  apply ranked_iff.mpr
  intro s
  obtain ⟨L,u,v⟩ := h s
  refine ⟨_,ψ_small _ _,small (budget_large n) (budget_ctrl n) (order g.key L)
    ⟨sorted ..,fun i a => u _ (mem_sort.mp a),?_⟩⟩
  intro s' e x d _
  obtain ⟨i,h,k⟩ := v s' e x d
  exact ⟨i,mem_sort.mpr h,k⟩

#print axioms fixed
end Cover

end
end SCG.Upper
