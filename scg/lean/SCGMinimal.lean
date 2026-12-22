import SCGMeasured

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Parts
variable {T : Parts D R} {v w : List (A × O)}

namespace History.Measured

variable (d : Measured T γ)

def Carries (h : T.History γ) : Prop :=
  Small D R (fee γ j) h.pt (raw h.log) (ψ j (h.time + extra j (d.val h)))

theorem advance (h : T.History γ) (ih : ∀ h', d.val h' < d.val h → d.Carries h')
    (e : P.ext h.pt s) (x : A) (a : D.on s x) (f : Fresh R (raw h.log) x) :
    ∃ b < ψ j (h.time + bill j (d.val h) (T.size x + 1)),
      Small D R (fee γ j) s (x::raw h.log) b := by
  have subs (y : A) (l : T.part y x) :
      ∃ b < ψ j (h.time + bill j (d.val h) (T.size x)),
        Small D R (fee γ j) s (y::raw h.log) b := by
    have r : Fresh R (raw h.log) y := fun z p q => f z p (T.inherits q l)
    obtain ⟨b,u,g⟩ := advance h ih e y (T.on a l) r
    exact ⟨b,u.trans_le ((d.scale h).grow (Nat.succ_le_of_lt (T.drop l))),g⟩
  obtain ⟨h',p,u,v,b⟩ := update d h e a f (T.size x) subs
  have w := ih h' b
  unfold Carries at w
  rw [p,v] at w
  refine ⟨_,?_,w⟩
  have sc := d.scale h'
  rw [u] at sc ⊢
  exact sc.next b
termination_by T.size x
decreasing_by exact T.drop l

theorem carry (h : T.History γ) : d.Carries h := by
  refine Small.mk (d.scale h).finish.bound ?_
  intro s x e a f
  have ih : ∀ h', d.val h' < d.val h → d.Carries h' := fun h' _ => carry h'
  obtain ⟨b,l,v⟩ := d.advance h ih e x a f
  exact ⟨b,l.trans ((d.scale h).item _),v⟩
termination_by d.val h
decreasing_by assumption

theorem rank (d : Measured T γ) (l : Λ ≤ γ) (c : Hull Λ ∅ γ) :
    Ranked D R (fee γ j) := by
  apply ranked_iff.mpr
  intro s
  let h : T.History γ := ⟨s,[],_,Window.initial l c,Live.nil _,trivial⟩
  exact ⟨_,ψ_small _ _,d.carry h⟩

end History.Measured

/-- Quantitative minimal-bad-sequence argument. One level of arbitrary
subobject ranks costs only an additive term below Λ. -/
theorem minimal (r : T.Rule γ) (l : Λ ≤ γ) (c : Hull Λ ∅ γ) :
    Ranked D R (fee γ j) := by
  obtain ⟨d⟩ := History.measured r
  exact d.rank l c

#print axioms History.Measured.carry
#print axioms minimal

end Parts

end
end SCG.Upper
