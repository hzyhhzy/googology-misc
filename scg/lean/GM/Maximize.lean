import GM.GraphClasses

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Maximum
open Buchholz Upper Ordinal
open scoped Ordinal
variable {X : Type} {R : X → X → Prop} {a b c d : O}

def Force (R : X → X → Prop) (f : O → X) (x y : Classes R) :=
  x < y ∨ ∃ i j, i < j ∧ j < candidate ∧ x ≤ project R (f i) ∧ project R (f j) ≤ y

variable {f : O → X}

theorem force_trans (r : ∀ x, R x x) (t : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (u : Copy R candidate f) :
    ∀ ⦃x y z⦄, Force R f x y → Force R f y z → Force R f x z := by
  rintro x y z (p|⟨i,j,a,b,c,d⟩) (q|⟨k,l,e,g,h,v⟩)
  · exact .inl (p.trans q)
  · exact .inr ⟨k,l,e,g,p.le.trans h,v⟩
  · exact .inr ⟨i,j,a,b,c,d.trans q.le⟩
  have w := u b (e.trans g) ((project_le r t _ _).mp (d.trans h))
  exact .inr ⟨i,l,(a.trans_le w).trans e,g,c,v⟩

theorem force_extends (r : ∀ x, R x x) (t : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (u : Copy R candidate f) : Extends R (Force R f) := by
  intro x y a
  have l := (project_le r t _ _).mpr a
  rintro (e|⟨i,j,k,v,p,q⟩)
  · exact l.not_gt e
  exact k.not_ge (u v (k.trans v) ((project_le r t _ _).mp ((q.trans l).trans p)))

/-- Types of well-ordered linear extensions on the quotient by mutual embedding. -/
def extensions (R : X → X → Prop) : Set O :=
  {a | ∃ s : Classes R → Classes R → Prop,
    ∃ _ : IsWellOrder _ s, Extends R s ∧ type s = a}

variable [IsWellFounded _ (Next R)]

theorem maximum (r : ∀ x, R x x) (t : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (h : SliceRealization R) (e : mot R = candidate) (x : X) :
    IsGreatest (extensions R) bmsOrdinal := by
  obtain ⟨f,u⟩ := whole r t h e x
  haveI := any_extension_wf _ (force_trans r t u) (force_extends r t u)
  obtain ⟨s,g,w⟩ := WellFounded.exists_well_order_ge (Force R f)
  have p : Extends R s := by
    intro x y a m
    rcases ((project_le r t _ _).mpr a).eq_or_lt with k|k
    · rw [k] at m
      exact irrefl _ m
    exact asymm (g _ _ (.inl k)) m
  have upper : ∀ a ∈ extensions R, a ≤ bmsOrdinal := by
    rintro _ ⟨z,_,y,rfl⟩
    exact (any_extension_le _ y).trans (e.trans bms_eq_psi.symm).le
  refine ⟨⟨s,w,p,le_antisymm (upper _ ⟨s,w,p,rfl⟩) ?_⟩,fun _ m => upper _ m⟩
  let k : SCG.earlier ↪r s := RelEmbedding.ofMonotone
    (fun v => project R (f (typein SCG.earlier v))) (by
      intro i j l
      exact g _ _ (.inr ⟨_,_,(typein_lt_typein _).mpr l,
        (typein_lt_type _ j).trans_eq bms_eq_psi,le_rfl,le_rfl⟩))
  exact k.ordinal_type_le

#print axioms maximum

end Maximum

end
end SCG.GMT
