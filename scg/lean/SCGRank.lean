import SCGNext

namespace SCG
noncomputable section
open scoped Classical
open IsWellFounded WellFounded
variable {A B C : Type} {R : A → A → Prop} {S : B → B → Prop} {T : C → C → Prop}
  {α β γ : Ordinal.{0}} {x : A}

/-- A bound includes a termination proof, even if no WQO instance is known. -/
def Bounded (R : A → A → Prop) (α : Ordinal.{0}) : Prop :=
  ∃ f : List A → Ordinal.{0}, (∀ {s t}, Next R t s → f t < f s) ∧ f [] ≤ α

theorem Bounded.mono (h : Bounded R α) (e : α ≤ β) : Bounded R β := by
  obtain ⟨f,s,b⟩ := h
  exact ⟨f,s,b.trans e⟩

theorem Bounded.wf (h : Bounded R α) : IsWellFounded _ (Next R) := by
  obtain ⟨f,s,_⟩ := h
  exact ⟨Subrelation.wf (fun e => s e)
    (InvImage.wf f (wellFounded_lt (α := Ordinal.{0})))⟩

theorem Bounded.le [IsWellFounded _ (Next R)] (h : Bounded R α) : mot R ≤ α := by
  obtain ⟨f,s,b⟩ := h
  suffices aux : ∀ l, rank (Next R) l ≤ f l from (aux []).trans b
  intro l
  induction l using (IsWellFounded.wf (r := Next R)).induction with
  | h l ih =>
    rw [rank_eq]
    exact Ordinal.iSup_le fun t => Order.succ_le_iff.mpr
      ((ih t.val t.property).trans_lt (s t.property))

theorem bounded_iff [IsWellFounded _ (Next R)] : Bounded R α ↔ mot R ≤ α :=
  ⟨Bounded.le,fun h => ⟨rank (Next R),fun e => rank_lt_of_rel e,h⟩⟩

theorem Bounded.reflect (h : Bounded S α) (f : A → B)
    (refl : ∀ x y, S (f x) (f y) → R x y) : Bounded R α := by
  obtain ⟨g,d,b⟩ := h
  refine ⟨g ∘ List.map f,?_,b⟩
  rintro s t ⟨x,rfl,e⟩
  apply d
  refine ⟨f x,rfl,?_⟩
  intro y hy hxy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact e z hz (refl z x hxy)

abbrev Avoid (R : A → A → Prop) (x : A) := {y // ¬R x y}

def restrictRel (R : A → A → Prop) (p : A → Prop) (x y : Subtype p) := R x.val y.val

abbrev remainder (R : A → A → Prop) (x : A) : Avoid R x → Avoid R x → Prop :=
  restrictRel R (fun y => ¬ R x y)

theorem Bounded.after (h : Bounded R α) (x : A) : ∃ β < α, Bounded (remainder R x) β := by
  obtain ⟨g,d,b⟩ := h
  refine ⟨g [x], (d ⟨x,rfl,by simp⟩).trans_le b,
    fun s => g (s.map Subtype.val ++ [x]),?_,le_rfl⟩
  rintro s t ⟨y,rfl,e⟩
  apply d
  refine ⟨y.val,rfl,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact e _ hu
  · obtain rfl := List.mem_singleton.mp hz
    exact y.property

private def trim (R : A → A → Prop) (x : A) (s : List A) : List (Avoid R x) :=
  s.filterMap (fun y => if h : ¬R x y then some ⟨y,h⟩ else none)

private theorem trim_mem {s : List A} {z : Avoid R x} (h : z ∈ trim R x s) : z.val ∈ s := by
  obtain ⟨y,hy,h⟩ := List.mem_filterMap.mp h
  split at h
  · obtain rfl := Option.some.inj h
    exact hy
  · contradiction

theorem bounded_iff_after :
    Bounded R α ↔ ∀ x, ∃ β < α, Bounded (remainder R x) β := by
  refine ⟨Bounded.after,fun h => ?_⟩
  choose b hb g d e using h
  let f := fun s : List A => if h : s ≠ [] then
    g (s.getLast h) (trim R (s.getLast h) s.dropLast) else α
  refine ⟨f,?_,by simp [f]⟩
  rintro s t ⟨y,rfl,w⟩
  by_cases hs : s = []
  · subst s
    simpa [f, trim] using (e y).trans_lt (hb y)
  · let x := s.getLast hs
    have a : ¬R x y := w _ (List.getLast_mem hs)
    have u : trim R x (y :: s.dropLast) = ⟨y,a⟩ :: trim R x s.dropLast := by
      simp [trim,a]
    simp only [f, ne_eq, List.cons_ne_nil, not_false_eq_true, dite_true, hs,
      List.dropLast_cons_of_ne_nil hs]
    rw [List.getLast_cons (a := y) hs, show trim R (s.getLast hs) _ = _ from u]
    apply d
    refine ⟨_,rfl,fun z hz => w _ ?_⟩
    exact List.mem_of_mem_dropLast (trim_mem hz)

#print axioms bounded_iff_after
#print axioms Bounded.wf
#print axioms Bounded.le

end
end SCG
