import GM.AllRepairs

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

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}

/-- Uniform charge allowing arbitrary paid labels in all internal
positions. Unlike the sharp bound this uses no degree assumption. -/
def vast : Charge := ⟨Λ,le_rfl,true⟩

theorem visible (P : SCG.Upper.Frame j) : Visible vast P :=
  fun _ => Hull.cardinal (Ω_pos _) ⊤

theorem oriented_vast (cap : IsCappedSurface S Shat)
    (y : Paid vast T.main (insideRel χ))
    (r : ∀ t, Paid vast (T.rim t) (χ.ΩS t.1).le)
    (g : Together A) : Paid vast (T.accepted A) linear := by
  apply y.withLight
  intro Q f e
  have w : cost cap (κo (j+1)) < κo (j+2) :=
    reserve_finite (one_lt_k _) _ (level_lt (Nat.lt_succ_self _))
  apply (outside_paid (T := T.pull f) (visible Q) (fun t => (r t).pull f)).withLight
  intro U h z
  obtain ⟨m⟩ := light_account (T := T.pull f) (Meter.ofLight e) z
  have t : BeforeCost Λ := fun a _ => ordinary a
  have p := t.solve m cap (below_limit _) (w.trans (below_limit _)) g
  exact Paid.of_ranked (visible _) (p.descend w (below_limit _).le)
    (show psi ⊤ (κo (j+2)) ≤ limit vast (j+2) from le_add_self)

theorem turn_paid (h : Paid b0 T.main (insideRel χ)) :
    Paid b0 (Turn.adjust T).main (insideRel χ.orient) :=
  (h.sum h).rename (f := Turn.mark) (fun _ _ m => Turn.fitsMark m)
    (fun _ _ _ _ _ e => Turn.mark_comp e)

theorem turn_rim (h : ∀ t, Paid b0 (T.rim t) (χ.ΩS t.1).le) :
    ∀ t, Paid b0 ((Turn.adjust T).rim t) (χ.orient.ΩS t.1).le :=
  fun t => (h t).rename (f := Prod.fst) (fun _ _ m => m.1)
    (fun _ _ _ a b l => ⟨l,a.2.trans b.2.symm⟩)

theorem Turn.paid (h : ∀ A, Together A → Paid b0 ((adjust T).accepted A) linear) :
    Paid b0 (T.accepted Set.univ) linear := by
  obtain ⟨B,z,v⟩ := direct χ
  refine (h _ v).rename (f := fun p : ColouredPainting χ => p.orient (B p) (z p)) ?_ ?_
  · exact fun s x k => ⟨Set.mem_range_self x,allowed (z x) k.2⟩
  rintro s x y _ _ ⟨a,b,g⟩
  exact ⟨a,b,g.of_orient⟩

theorem all_vast (cap : IsCappedSurface S Shat) (y : Paid vast T.main (insideRel χ))
    (r : ∀ t, Paid vast (T.rim t) (χ.ΩS t.1).le) :
    Paid vast (T.accepted Set.univ) linear :=
  Turn.paid fun _ g => oriented_vast (T := Turn.adjust T) cap (turn_paid y) (turn_rim r) g

theorem all_sharp (cap : IsCappedSurface S Shat)
    (m : Meter T.main (insideRel χ) d) (u : d < Ω₃)
    (r : ∀ t, Paid highCharge (T.rim t) (χ.ΩS t.1).le) :
    Paid highCharge (T.accepted Set.univ) linear := by
  apply Turn.paid
  intro A h
  have v : Hessenberg.plus d d < Ω₃ := Hessenberg.plus_small _ u u
  exact ordinary_sharp (T := Turn.adjust T) ((m.sum m).map Turn.mark
    (fun _ _ e => Turn.fitsMark e) (fun _ _ _ _ _ w => Turn.mark_comp w)) cap v (turn_rim r) h

#print axioms all_vast
#print axioms all_sharp

end Paint

end
end SCG.GMT
