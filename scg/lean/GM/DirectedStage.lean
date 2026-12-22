import GM.Escort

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

def separate (c : Critical T) (t : Set S → ℕ) : Critical (Separate.adjust t T) where
  binary := by
    rintro s u _ _ ⟨(a|a),e,_,k⟩ ⟨(b|b),i,_,l⟩ <;>
      simp only [Separate.move,Sum.inl.injEq,reduceCtorEq] at k l
    · cases k; cases l; exact ⟨_,_,rfl,rfl,c.binary s u _ _ e i⟩
  ternary := by
    refine (c.ternary.send (Separate.put_inj 1) (fun _ => True)
      (S := (Separate.scheme χ t).Ω3.le) (fun _ _ _ _ r => ⟨_,_,rfl,rfl,r⟩)).weak ?_
    rintro s z ⟨(a|a),h,_,e⟩
    · cases e
    exact ⟨a,h,trivial,Sum.inr.inj e⟩

def Earlier (j : ℕ) (l : O) :=
  ∀ {P : SCG.Upper.Frame j} {S Shat α : Type} [TopologicalSpace S] [TopologicalSpace Shat]
    {χ : ColourScheme S α} {T : Palette P χ} {d : O},
    ∀ (m : Account T d) (cap : IsCappedSurface S Shat),
      m.level cap < l → IsOrientableSurface S → Critical T →
        ∀ A, Together A → Protected A → Ranked (T.accepted A) linear (Due m cap highCharge)

structure Stage (m : Account T d) (cap : IsCappedSurface S Shat) (f : Base P Q)
    (A : Set (ColouredPainting χ)) : Prop where
  early : Earlier j (m.level cap)
  prior : Imports f (UpTo m cap)
  ori : IsOrientableSurface S
  crit : Nonempty (Critical T)
  cls : IsPaintingClass χ A
  guard : Protected A

namespace Stage
variable {A' : Set (ColouredPainting χ')}

theorem earlier (p : Stage m cap f A) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (v : n.level c < m.level cap) (g : Together A') (o : IsOrientableSurface S')
    (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') linear :=
  Imports.earlier p.prior v (p.early n c v o t A' g r)

theorem simple (p : Stage m cap f A) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (e : IsSimplerThan Shat' Shat) (g : Together A') (o : IsOrientableSurface S')
    (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') linear :=
  p.earlier n c (Slots.genus (difficulty_lt e)) g o t r

theorem fewer (p : Stage m cap f A) (n : Account T' d) (c : IsCappedSurface S' Shat')
    (h : Shat' ≃ₜ Shat) (v : numCuffs S' < numCuffs S)
    (g : Together A') (o : IsOrientableSurface S') (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') linear := by
  refine p.earlier n c ?_ g o t r
  unfold Account.level
  rw [difficulty_same h]
  exact Slots.cuffs v

theorem homeo (p : Stage m cap f A) (n : Account T' d) (e : S' ≃ₜ S)
    (v : n.slots.value < m.slots.value ∨
      n.slots.value = m.slots.value ∧ χ'.Φ.shortSides.ncard < χ.Φ.shortSides.ncard)
    (g : Together A') (t : Critical T') (r : Protected A') :
    Light ((T'.pull f).accepted A') linear := by
  refine p.earlier n (cap.ofHomeo e) ?_ g (isOrientable_of_homeo e p.ori) t r
  unfold Account.level
  rw [numCuffs_eq e]
  rcases v with u|⟨a,u⟩
  · exact Slots.sides u
  exact Slots.shorts a u

end Stage
#print axioms separate
#print axioms Stage.homeo

end Critical

end Paint

end
end SCG.GMT
