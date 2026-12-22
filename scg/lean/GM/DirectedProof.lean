import GM.DirectedRep
import GM.DirectedRim
import GM.DirectedFree
import GM.DirectedSide
import GM.DirectedLow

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



namespace Critical

section
variable [T2Space S] [T2Space Shat] [Infinite α] {hd : χ.IsDisjoint}

theorem Stage.outside (ph : Stage m cap f A) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (u : Anchor T x) : Perimeter b0 cap hd ((T.pull f).accepted A) x := by
  intro n hn _ ω h
  exact ⟨rep_repair ph v hd _,dist_repair ph v hd ph.cls,free_repair ph v hd ph.cls,
    fun t z => side_repair ph v hd ph.cls u _ (by omega) z (h t z)⟩

theorem available (z : Earlier j (m.level cap)) (hd : χ.IsDisjoint)
    (o : IsOrientableSurface S) (c : Critical T)
    (cl : IsPaintingClass χ A) (cs : Protected A) :
    Available hd m cap A := by
  constructor
  · intro Q f h b _ v
    have ph : Stage m cap f A := ⟨z,h,o,⟨c⟩,cl,cs⟩
    exact low_bound ph v cl
  intro s x _ t Q f h b _ v
  have ph : Stage (m.pull (forgetState s)) cap f A := ⟨z,h,o,⟨c.pull _⟩,cl,cs⟩
  exact ⟨low_bound ph v cl,ph.outside v hd (anchor t)⟩

end

theorem directed (j : ℕ) (l : O) : Earlier j l := by
  intro P S Shat α _ _ χ T d m cap g o t A z r
  have : T2Space S := χ.isSurface.2.1
  have : T2Space Shat := cap.isSurface.2.1
  have e : Earlier j (m.level cap) := directed j (m.level cap)
  obtain ⟨i,w⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
  let f := Separate.mark χ i
  have v : Protected (f.map '' A) := by
    rintro _ ⟨x,u,rfl⟩
    exact r _ u
  have k := (z.map f).closed
  have a := t.separate i
  have h := available (m := Separate.account i m) (cap := cap) e (Separate.apart χ w)
    o a k v.close
  obtain ⟨q⟩ := a.step k v.close h
  refine ⟨q.map f.map ?_ (fun _ _ _ _ _ p => Separate.back i p)⟩
  exact fun s x u => ⟨in_class (mem_image_of_mem _ u.1),Separate.allowed i u.2⟩
termination_by l
decreasing_by assumption

theorem bound (c : Critical T) (m : Account T d) (cap : IsCappedSurface S Shat)
    (o : IsOrientableSurface S) (g : Together A) (r : Protected A) :
    Paid highCharge (T.accepted A) linear :=
  ticket_finite (directed j (m.level cap+1) m cap (Order.lt_succ _) o c A g r) (Visible.high _)

/-- At the critical ternary level the rim can carry computation of
arbitrary price below the target. No extra copy of Ω₃ is used. -/
theorem paid (c : Critical T) (cap : IsCappedSurface S Shat)
    (o : IsOrientableSurface S) (g : Together A) (r : Protected A)
    (y : ∀ t, Paid highCharge (T.rim t) (χ.ΩS t.1).le) :
    Paid highCharge (T.accepted A) linear := by
  apply (outside_paid (Visible.high _) y).withLight
  intro Q h p
  obtain ⟨m⟩ := light_account c.meter p
  exact (c.pull h).bound m cap o g r

#print axioms directed
#print axioms paid
end Critical

end Paint

end
end SCG.GMT
