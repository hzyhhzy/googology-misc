import GM.GuestColour
import GM.PivotProof
import GM.PinProof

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


namespace Pivot.Guests
open Pins
variable {rot : Pivot χ.Ω3} {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)}

variable {e : Set S} {o : SurfaceOrientation S} {t : Set S → Spin}

def negative (o : SurfaceOrientation S) (x : ColouredPainting χ) (e : Set S) :=
  (tilde e).ncard = 3 ∧ ¬Right o (closure e) (x.Γ.γ e)

def make (o : SurfaceOrientation S) (x : ColouredPainting χ) :=
  x.orient (negative o x) (fun _ h => h.1)

theorem pos (o : SurfaceOrientation S) (x : ColouredPainting χ) :
    positive o (make o x) := by
  intro e m d
  change Right o (closure e) (if negative o x e then swapTail (x.Γ.γ e) else x.Γ.γ e)
  split
  · rename_i b
    have g := Pivot.fix (x := x) (p := Equiv.swap 1 2) m d (Or.inr (Or.inr rfl)) b.2
    obtain ⟨a,c,k,i⟩ := x.Γ.exists_three m d
    rw [i] at g ⊢
    exact g
  rename_i z
  exact not_not.mp fun h => z ⟨d,h⟩

theorem allowed (a : rot.Polar o x) (u : T.Allows s x) :
    (account rot T).Allows s (make o x) := by
  refine ⟨?_,?_,(Turn.allowed (B := negative o x) (fun _ h => h.1) u).long⟩
  · intro e m k d
    exact ⟨u.two _ m k d,((make o x).internal_2_mem e m k d).2⟩
  intro e m k d
  refine ⟨u.three _ m k d,fun y => ?_⟩
  change decide (¬negative o x e) = true
  exact decide_eq_true (fun h => h.2 (a _ m d y))

theorem few (w : Access rot T v) (m : q ∈ v) (a : Few N q x)
    (z : Bool) (t : Set S → Spin) (o : SurfaceOrientation S) :
    Few N (flag z q) (make o (rot.rep t x)) := by
  refine a.transport id ?_
  rintro e ⟨i,k,r⟩
  refine ⟨e,⟨i,k,?_⟩,rfl⟩
  cases q with
  | inl q =>
    have h : (tilde e).ncard = 2 ∧ χ.Ω2.le q ((rot.rep t x).φ e) := ⟨r.1,r.2.1⟩
    rw [φ,skip _ h.1,rot.one] at h
    exact h
  | inr q =>
    have h : (tilde e).ncard = 3 ∧ χ.Ω3.le q ((rot.rep t x).φ e) := ⟨r.1,r.2.1⟩
    rw [φ] at h
    have b : ¬rot.active (x.φ e) :=
      fun y => w.fixed _ m ((rot.compat _ _ h.2).1.mpr ((rot.stays _ _).mpr y))
    rw [rot.still _ _ b] at h
    exact h

theorem orientable (cap : IsCappedSurface S Shat) (o : SurfaceOrientation S)
    (w : Access rot T v) (r : Protected A) (c : Scarce A N v) :
    Paid highCharge (T.accepted A) rot.flex := by
  let B := {y | ∃ x ∈ A, ∃ t, y = make o (rot.rep t x)}
  have g : Together B := by
    refine Or.inr ⟨o,?_⟩
    rintro _ ⟨x,_,t,rfl⟩
    exact pos _ _
  have i : Protected B := by
    rintro _ ⟨x,a,t,rfl⟩
    exact r x a
  have l : Scarce B N (double v) := by
    rintro _ ⟨x,a,t,rfl⟩ b m
    obtain ⟨q,k,z,rfl⟩ := record m
    exact few w k (c _ a _ k) z t o
  have a := Pins.paid cap ⟨o⟩ w.accounted g i l
  refine a.represent (fun x y => ∃ t, y = make o (rot.rep t x)) ?_ ?_
  · rintro s x ⟨b,u⟩
    obtain ⟨t,d,z⟩ := polarize o w.room u
    exact ⟨_,⟨⟨x,b,t,rfl⟩,allowed z d⟩,t,rfl⟩
  rintro x y _ _ ⟨t,rfl⟩ ⟨u,rfl⟩ ⟨v,e,h⟩
  exact Pivot.both (t := t) (u := u) ⟨v,e,h.of_orient⟩

#print axioms orientable

end Pivot.Guests

end Paint

end
end SCG.GMT
