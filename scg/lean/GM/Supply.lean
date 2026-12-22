import GM.Palette

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

structure Funded (b0 : Charge) (T : Palette P χ) : Prop where
  main : Paid b0 T.main (insideRel χ)
  rim : ∀ t, Paid b0 (T.rim t) (χ.ΩS t.1).le

variable {T : Palette P χ}

theorem Funded.pull (a : Funded b0 T) (f : Base P Q) : Funded b0 (T.pull f) :=
  ⟨a.main.pull f,fun t => (a.rim t).pull f⟩

theorem Account.funded (a : Account T d) (v : Visible b0 P) : Funded b0 T :=
  ⟨a.main.paid v,fun t => (a.rim t).paid v⟩

inductive Readable (χ : ColourScheme S α) : α → (α ⊕ α) → Prop
  | two {z} : z ∈ χ.Ω2.E → Readable χ z (.inl z)
  | three {z} : z ∈ χ.Ω3.E → Readable χ z (.inr z)

def Palette.inside (T : Palette P χ) : Family P α where
  on s a := (T.main.on s (.inl a) ∧ a ∈ χ.Ω2.E) ∨ (T.main.on s (.inr a) ∧ a ∈ χ.Ω3.E)
  grow h m := m.imp (fun k => ⟨T.main.grow h k.1,k.2⟩) (fun k => ⟨T.main.grow h k.1,k.2⟩)

theorem Funded.inside (a : Funded b0 T) : Paid b0 T.inside χ.unionLE := by
  refine a.main.represent (Readable χ) ?_ ?_
  · rintro s z (⟨b,c⟩|⟨b,c⟩)
    · exact ⟨_,b,.two c⟩
    exact ⟨_,b,.three c⟩
  rintro x y _ _ (⟨e⟩|⟨e⟩) (⟨g⟩|⟨g⟩) r <;> cases r
  · exact Or.inl ⟨e,g,by assumption⟩
  exact Or.inr (Or.inl ⟨e,g,by assumption⟩)

def Palette.atSide (T : Palette P χ) (t : χ.Φ.sides) : Family P α where
  on s z := z ∈ (χ.ΩS t.1).E ∧ ∀ e : χ.Φ.isLong t.1, (T.rim ⟨t.1,t.2,e⟩).on s z
  grow h m := ⟨m.1,fun e => (T.rim _).grow h (m.2 e)⟩

theorem Funded.side (a : Funded b0 T) (t : χ.Φ.sides) : Paid b0 (T.atSide t) χ.unionLE := by
  by_cases h : χ.Φ.isLong t.1
  · exact (a.rim ⟨t.1,t.2,h⟩).rename (f := id) (fun _ _ k => k.2 h)
      (fun _ _ _ u v g => Or.inr (Or.inr ⟨_,t.2,u.1,v.1,g⟩))
  refine (Paid.finite a.main.vis (allOf P Unit) Eq (fun _ => rfl)).rename
    (f := fun _ => ()) (fun _ _ _ => trivial) ?_
  intro _ x y e g _
  have m := χ.short_singleton t.val ⟨t.property,h⟩
  have q : x = χ.shortElem t.val := by simpa only [m,Set.mem_singleton_iff] using e.1
  have r : y = χ.shortElem t.val := by simpa only [m,Set.mem_singleton_iff] using g.1
  subst x y
  exact Or.inr (Or.inr ⟨_,t.2,e.1,g.1,(χ.ΩS _).refl _ e.1⟩)

theorem Funded.supply (a : Funded b0 T) : Paid b0 T.supply χ.unionLE := by
  let V : Family P α := {
    on := fun s x => ∃ t, (T.atSide t).on s x
    grow := by
      rintro _ _ _ h ⟨t,u⟩
      exact ⟨t,(T.atSide t).grow h u⟩ }
  have : Finite χ.Φ.sides := χ.Φ.finite_sides.to_subtype
  have k := Paid.sigma (C := fun _ : χ.Φ.sides => α)
    (U := T.atSide) (T := fun _ => χ.unionLE) a.main.vis a.side
  have b : Paid b0 V χ.unionLE := by
    refine k.represent (fun x u => u.2 = x) ?_ ?_
    · rintro s x ⟨t,h⟩
      exact ⟨⟨t,x⟩,h,rfl⟩
    rintro _ _ _ _ rfl rfl e
    cases e
    assumption
  refine fixed_union a.inside b ?_
  rintro s x (l|l|⟨t,m,h,v⟩)
  · exact Or.inl (Or.inl l)
  · exact Or.inl (Or.inr l)
  exact Or.inr ⟨⟨t,m⟩,h,v⟩

#print axioms Funded.supply

end Paint

end
end SCG.GMT
