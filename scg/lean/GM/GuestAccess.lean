import GM.PivotStage
import GM.PivotTag
import GM.PinWheel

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

structure Access (rot : Pivot χ.Ω3) (T : Palette P χ) (v : List (α ⊕ α))
    : Prop extends Budget T v where
  room : rot.Room T
  fixed : ∀ x, .inr x ∈ v → ¬rot.active x
  mobile : rot.Mobile (erase T v)

theorem Access.pull (a : Access rot T v) (f : Base P Q) : Access rot (T.pull f) v :=
  ⟨a.toBudget.pull f,a.room.pull f,a.fixed,a.mobile.pull f⟩

theorem Access.mobile₀ (a : Access rot T []) : rot.Mobile T :=
  fun s x m => a.mobile s x ⟨m,by simp [sound]⟩

theorem Access.tail (a : Access rot T (q::v)) : Access rot (trim T q) v := by
  refine ⟨a.toBudget.tail,?_,fun _ h => a.fixed _ (List.mem_cons_of_mem _ h),?_⟩
  · rintro s x ⟨h,_⟩ u
    obtain ⟨p,g,w⟩ := a.room s x h u
    refine ⟨p,g,w,?_⟩
    intro m
    cases m with
    | right m =>
      exact a.fixed _ (List.mem_cons_self ..) ((rot.compat _ _ m).1.mpr ((rot.stays _ _).mpr u))
  rintro s x ⟨⟨m,d⟩,i⟩
  refine a.mobile s x ⟨m,?_⟩
  intro b h
  rcases List.mem_cons.mp h with rfl|e
  · exact d
  exact i b e

theorem Access.send {mv : α ⊕ α → β ⊕ β} {spin : Pivot χ'.Ω3}
    (a : Access rot T v) (r : Recode χ χ' mv) (z : rot.Extends spin.toMotion r.three)
    (h : ∀ s b, T'.main.on s b ↔ ∃ c, T.main.on s c ∧ mv c = b)
    (u : Budget T' (v.map mv)) : Access spin T' (v.map mv) := by
  have e : ∀ s b, T'.tri.on s b → ∃ c, T.tri.on s c ∧ r.three c = b := by
    intro s b m
    obtain ⟨x,k,t⟩ := (h s _).mp m
    cases x with
    | inl x => rw [r.left] at t; cases t
    | inr x => exact ⟨x,k,Sum.inr.inj ((r.right _).symm.trans t)⟩
  refine ⟨u,?_,?_,?_⟩
  · intro s b m y
    obtain ⟨x,k,rfl⟩ := e _ _ m
    obtain ⟨p,g,t⟩ := a.room s x k ((z x).1.mp y)
    refine ⟨p,g,(h _ _).mpr ⟨_,t,?_⟩⟩
    rw [r.right,(z x).2]
  · intro x m
    obtain ⟨b,k,t⟩ := List.mem_map.mp m
    cases b with
    | inl b => rw [r.left] at t; cases t
    | inr b =>
      rw [r.right] at t
      rw [← Sum.inr.inj t,(z b).1]
      exact a.fixed _ k
  rintro s b ⟨m,y⟩
  obtain ⟨x,k,rfl⟩ := e _ _ m
  refine (z x).1.mpr (a.mobile s x ⟨k,r.back ?_⟩)
  rw [r.right]
  exact y

theorem Access.tag (a : Access rot T v) (j : Set S → ℕ) :
    Access (Pivot.tag (χ := χ) rot j) (Separate.adjust j T) (v.map Separate.move) := by
  refine a.send (tagging χ j) (tag_ext (χ := χ) rot j) ?_ (a.toBudget.tag j)
  exact fun _ _ => ⟨fun ⟨x,k,_,e⟩ => ⟨x,k,e⟩,fun ⟨x,k,e⟩ => ⟨x,k,trivial,e⟩⟩

variable {Γ : GM19.Painting S} {K : GM19.Drawing S} {ψ : S' → S}
  [T2Space S] [T2Space S'] {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ}
  {hF : IsFeature χ.Φ K} {flip : Set S' → Bool}

theorem Access.cut (a : Access rot T v) :
    Access (χ := fragScheme χ a₀ D₀ hF flip) rot (Slice.palette T a₀ D₀ hF flip) v :=
  ⟨a.toBudget.cut,a.room,a.fixed,a.mobile⟩

#print axioms Access.tail
#print axioms Access.tag

end Pivot.Guests

end Paint

end
end SCG.GMT
