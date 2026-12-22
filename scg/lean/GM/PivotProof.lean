import GM.PivotLow
import GM.PivotRep
import GM.PivotSide
import GM.PivotFree
import GM.PivotRim
import GM.PivotPositive
import GM.PivotTag
import GM.DirectedProof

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

namespace Pivot
variable {rot : Pivot χ.Ω3}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}

section
variable [T2Space S] [T2Space Shat] [Infinite α] {hd : χ.IsDisjoint}

theorem Stage.outside (ph : Stage rot m cap f A) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (u : Anchor T x) : Perimeter rot b0 cap hd ((T.pull f).accepted A) x := by
  intro n hn _ ω h
  exact ⟨rep_repair ph v hd _,dist_repair ph v hd ph.cls,free_repair ph v hd ph.cls,
    fun t z => side_repair ph v hd ph.cls u _ (by omega) z (h t z)⟩

theorem available (z : Earlier j (m.level cap)) (hd : χ.IsDisjoint)
    (w : rot.Room T) (i : rot.Mobile T) (c : Critical T)
    (cl : IsPaintingClass χ A) (cs : Protected A) :
    Available rot hd m cap A := by
  constructor
  · intro Q f h b _ v
    have ph : Stage rot m cap f A := ⟨z,h,w,i,⟨c⟩,cl,cs⟩
    exact low_bound ph v cl
  intro s x _ t Q f h b _ v
  have ph : Stage rot (m.pull (forgetState s)) cap f A := ⟨z,h,w.pull _,i.pull _,⟨c.pull _⟩,cl,cs⟩
  exact ⟨low_bound ph v cl,ph.outside v hd (anchor t)⟩

end

theorem turn (c : Critical T) (m : Account T d) (cap : IsCappedSurface S Shat)
    (w : rot.Room T) (i : rot.Mobile T) (r : Protected A) (o : SurfaceOrientation S) :
    Ranked (T.accepted A) rot.flex (Due m cap highCharge) := by
  let B := {y : ColouredPainting χ | positive o y ∧ ∃ x ∈ A, ∃ t, rot.rep t x = y}
  have g : Together B := Or.inr ⟨o,fun _ h => h.1⟩
  have h : Protected B := by
    rintro _ ⟨_,x,d,t,rfl⟩
    exact r x d
  refine Encoding.ranked (E := T.accepted B) (S := linear)
    ⟨fun _ x y => ∃ t, rot.rep t x = y,fun _ d => d,?_,?_⟩
    (Critical.directed j (m.level cap+1) m cap (Order.lt_succ _) ⟨o⟩ c B g h)
  · rintro s x ⟨a,u⟩
    obtain ⟨t,d,z⟩ := polarize o w u
    exact ⟨_,⟨⟨fun e m l => z e m l (i s _ (d.three _ m (inner_three (x := rot.rep t x) m l) l)),
      x,a,t,rfl⟩,d⟩,t,rfl⟩
  rintro _ x y _ _ ⟨t,rfl⟩ ⟨u,rfl⟩ l
  exact both l

theorem universal (j : ℕ) (l : O) : Earlier j l := by
  intro P S Shat α _ _ χ T d m cap g rot W I t A r
  have : T2Space S := χ.isSurface.2.1
  have : T2Space Shat := cap.isSurface.2.1
  by_cases o : IsOrientableSurface S
  · exact turn t m cap W I r o.some
  have z : Together A := Or.inl o
  have e : Earlier j (m.level cap) := universal j (m.level cap)
  obtain ⟨i,w⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
  let f := Separate.mark χ i
  have v : Protected (f.map '' A) := by
    rintro _ ⟨x,u,rfl⟩
    exact r _ u
  have k := (z.map f).closed
  have a := t.separate i
  have h := available (m := Separate.account i m) (cap := cap) e (Separate.apart χ w)
    (W.tag i) (I.tag i) a k v.close
  obtain ⟨q⟩ := main_step a k v.close h
  refine ⟨q.map f.map ?_ (fun _ _ _ _ _ p => from_map (tag_ext (χ := χ) rot i) p)⟩
  exact fun s x u => ⟨in_class (mem_image_of_mem _ u.1),Separate.allowed i u.2⟩
termination_by l
decreasing_by assumption
theorem bound (c : Critical T) (m : Account T d) (cap : IsCappedSurface S Shat)
    (w : rot.Room T) (i : rot.Mobile T) (r : Protected A) :
    Paid highCharge (T.accepted A) rot.flex :=
  ticket_finite (universal j (m.level cap+1) m cap (Order.lt_succ _) rot w i c A r) (Visible.high _)

/-- No orientability assumption, with the full critical price for
ternary marks and no second copy of that price. -/
theorem paid (c : Critical T) (cap : IsCappedSurface S Shat)
    (w : rot.Room T) (i : rot.Mobile T) (r : Protected A)
    (y : ∀ t, Paid highCharge (T.rim t) (χ.ΩS t.1).le) :
    Paid highCharge (T.accepted A) rot.flex := by
  apply (outside_paid (Visible.high _) y).withLight
  intro Q h p
  obtain ⟨m⟩ := light_account c.meter p
  exact bound (c.pull h) m cap (w.pull _) (i.pull _) r

#print axioms universal
#print axioms paid

end Pivot

end Paint

end
end SCG.GMT
