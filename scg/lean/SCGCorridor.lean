import SCGPassage

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
structure Corridor (G : Graph V) (t s : Set V) extends Flow G where
  sub : t ⊆ s
  balance : ∀ v ∈ s, v ∉ t → toFlow.div v = 0
  outer : ∀ q, G.Out s q → toFlow.u q = 1

namespace Corridor

variable {c : Corridor G t s}

theorem same (c : Corridor G t s) (m : p.1 ∈ s) (n : p.1 ∉ t)
    (a : p.1 = q.1) (h : c.u p = 1) (b : c.u q = 1) : p = q := by
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  obtain rfl : x = y := a
  exact Prod.ext rfl (c.toFlow.single (c.balance _ m n) i j (h.trans b.symm) (by rw [h]; decide))

inductive Lead (c : Corridor G t s) : Dart V → Dart V → Prop
  | out {p : Dart V} : G.Out s p → Lead c p p
  | step {p q r : Dart V} : p.1 ∈ s → c.u p = 1 → (G.mate p).1 = q.1 →
      q.1 ∉ t → Lead c q r → Lead c p r

namespace Lead

theorem start (h : c.Lead p r) : p.1 ∈ s := by
  cases h with
  | out a => exact a.1
  | step a => exact a

theorem active (h : c.Lead p r) : c.u p = 1 := by
  cases h with
  | out a => exact c.outer _ a
  | step _ a => exact a

theorem used (h : c.Lead p r) : G.Used p := by
  intro e
  have d := c.toFlow.flip p
  rw [e,h.active] at d
  omega

theorem away (h : c.Lead p r) : (G.mate p).1 ∉ t := by
  cases h with
  | out a => exact fun m => a.2 (c.sub m)
  | step _ _ e n => exact e.symm ▸ n

theorem to_end (h : c.Lead p r) : G.Out s r := by
  induction h with
  | out a => exact a
  | step _ _ _ _ _ ih => exact ih

theorem ends (h : c.Lead p r) (a : (G.mate p).1 ∉ s) : r = p := by
  cases h with
  | out => rfl
  | step _ _ e _ h => exact (a (e.symm ▸ h.start)).elim

theorem through (h : c.Lead p r) (a : (G.mate p).1 ∈ s) :
    ∃ q, (G.mate p).1 = q.1 ∧ c.Lead q r := by
  cases h with
  | out k => exact (k.2 a).elim
  | step _ _ e _ h => exact ⟨_,e,h⟩

theorem unique {r' : Dart V} (h : c.Lead p r) (k : c.Lead p r') : r = r' := by
  induction h with
  | out m => exact (k.ends m.2).symm
  | @step p q r _ _ e n a ih =>
    obtain ⟨w,u,v⟩ := k.through (e.symm ▸ a.start)
    obtain rfl := c.same a.start n (e.symm.trans u) a.active v.active
    exact ih v

theorem line {r' : Dart V} (h : c.Lead p r) (k : c.Lead q r') (eq : G.line p = G.line q) :
    r = r' := by
  rcases line_eq eq with rfl|e
  · exact h.unique k
  have u := h.active
  rw [e,c.toFlow.flip,k.active] at u
  omega

theorem prev (h : c.Lead p r) (n : p.1 ∉ t) : ∃ q, c.Lead q r ∧ (G.mate q).1 = p.1 := by
  rcases p with ⟨w,i⟩
  obtain ⟨j,d⟩ := c.toFlow.negative (c.balance _ h.start n) i h.active
  have m : (G.mate (w,j)).1 ∈ s := by
    by_contra k
    have q := c.outer (w,j) ⟨h.start,k⟩
    exact (by decide : (1 : ℤ) ≠ -1) (q.symm.trans d)
  have k : c.u (G.mate (w,j)) = 1 := by rw [c.toFlow.flip,d]; decide
  exact ⟨_,.step m k (by simp) n h,by simp⟩

end Lead

theorem begins [Finite V] (c : Corridor G t s) (b : G.Out s r) :
    ∃ p, G.Out t p ∧ c.Lead p r := by
  by_contra! no
  let A := {p : Dart V // c.Lead p r}
  have miss (q : A) : q.val.1 ∉ t := fun v =>
    no q.val ⟨v,q.property.away⟩ q.property
  choose z h u using fun p : A => p.property.prev (miss p)
  let f : A → A := fun p => ⟨z p,h p⟩
  have inj : Function.Injective f := by
    intro p q e
    have d : z p = z q := congrArg Subtype.val e
    have a := (u p).symm.trans ((congrArg (fun v => (G.mate v).1) d).trans (u q))
    exact Subtype.ext (c.same p.property.start (miss p) a p.property.active q.property.active)
  obtain ⟨v,y⟩ := Finite.surjective_of_injective inj ⟨r,.out b⟩
  have k : z v = r := congrArg Subtype.val y
  exact b.2 ((congrArg (fun v => (G.mate v).1) k).symm.trans (u v) ▸ v.property.start)

#print axioms begins
end Corridor

end
end SCG.Graph
