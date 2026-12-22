import GM.GuestAccess
import GM.Vast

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

def flag (z : Bool) : α ⊕ α → (α × Bool) ⊕ (α × Bool)
  | .inl a => .inl (a,true)
  | .inr a => .inr (a,z)

def double (v : List (α ⊕ α)) := v.map (flag true) ++ v.map (flag false)

theorem recorded {z : Bool} (h : q ∈ v) : flag z q ∈ double v := by
  cases z
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  exact List.mem_append_left _ (List.mem_map_of_mem h)

theorem record {a} (h : a ∈ double v) : ∃ q ∈ v, ∃ z, flag z q = a := by
  rcases List.mem_append.mp h with k|k
  · obtain ⟨q,g,rfl⟩ := List.mem_map.mp k
    exact ⟨q,g,true,rfl⟩
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp k
  exact ⟨q,g,false,rfl⟩

def clean (rot : Pivot χ.Ω3) : (α × Bool) ⊕ (α × Bool) → Prop
  | .inl a => a.2 = true
  | .inr a => rot.active a.1 → a.2 = true

def account (rot : Pivot χ.Ω3) (T : Palette P χ) : Palette P χ.orient :=
  ⟨(Turn.adjust T).main.subset (clean rot),(Turn.adjust T).rim⟩

theorem two {a : α × Bool} (h : (erase (account rot T) (double v)).bin.on s a) :
    (erase T v).bin.on s a.1 ∧ a.2 = true := by
  refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
  intro q i l
  cases l with
  | left l => exact h.2 _ (recorded (z := true) i) (either.left ⟨l,Eq.symm h.1.2⟩)

theorem three (w : Access rot T v) {a : α × Bool}
    (h : (erase (account rot T) (double v)).tri.on s a) :
    (erase T v).tri.on s a.1 ∧ a.2 = true := by
  have u : (erase T v).tri.on s a.1 := by
    refine ⟨h.1.1,?_⟩
    intro q i l
    cases l with
    | right l => exact h.2 _ (recorded (z := a.2) i) (either.right ⟨l,rfl⟩)
  exact ⟨u,h.1.2 (w.mobile _ _ u)⟩

theorem Access.accounted (w : Access rot T v) :
    Budget (account rot T) (double v) := by
  let c := w.clean.some
  refine ⟨⟨(turn_paid w.funded.main).sub (fun _ _ u => u.1),turn_rim w.funded.rim⟩,?_,⟨?_,?_⟩⟩
  · intro a h
    obtain ⟨q,i,z,rfl⟩ := record h
    have g := w.legal _ i
    cases q with
    | inl a => exact ⟨g,rfl⟩
    | inr a => exact g
  · intro s t x y u r
    exact ⟨c.binary s t _ _ (two u).1 (two r).1,(two u).2.trans (two r).2.symm⟩
  exact c.ternary.map Prod.fst (fun _ _ a => (three w a).1)
    (fun _ _ _ a b h => ⟨h,(three w a).2.trans (three w b).2.symm⟩)

#print axioms Access.accounted

end Pivot.Guests

end Paint

end
end SCG.GMT
