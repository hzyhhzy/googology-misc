import GM.Uniform
import GM.Selected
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



open Hessenberg

def Palette.bin (T : Palette P χ) : Family P α :=
  ⟨fun s z => T.main.on s (.inl z),fun u h => T.main.grow u h⟩

def Palette.tri (T : Palette P χ) : Family P α :=
  ⟨fun s z => T.main.on s (.inr z),fun u h => T.main.grow u h⟩

/-- There is a single binary symbol up to comparison. The ternary
supply is allowed to reach Ω₃, with no bound strictly below it. -/
structure Critical (T : Palette P χ) where
  binary : ∀ s t u v, T.bin.on s u → T.bin.on t v → χ.Ω2.le u v
  ternary : Meter T.tri χ.Ω3.le Ω₃

namespace Critical

def pull (c : Critical T) (f : Base P Q) : Critical (T.pull f) :=
  ⟨fun _ _ u v => c.binary _ _ u v,c.ternary.pull f⟩

theorem pairs (c : Critical T) {t : P.Pt} (u : T.Allows s x) (v : T.Allows t y) :
    samePairs x y :=
  fun _ i a b _ l p q => c.binary s t _ _ (u.two _ i a b) (v.two _ l p q)

def meter (c : Critical T) : Meter T.main (insideRel χ) (Hessenberg.plus 1 Ω₃) :=
  ((Meter.unit (D := T.bin) (fun s => c.binary s s)).sum c.ternary).weak
    (by rintro _ (_|_) h <;> exact h)

def residualMeter (c : Critical T) {z : α} (h : T.tri.on s z) :
    Meter ((T.pull (forgetState s)).cut (.inr z)) (insideRel χ)
      (Hessenberg.plus 1 (c.ternary.rank.val s [z])) :=
  ((Meter.unit (D := T.bin) (fun s => c.binary s s)).pull
    (forgetState s) |>.sum (c.ternary.next h)).weak (by
      rintro _ (u|u) ⟨m,n⟩
      · exact m
      exact ⟨m,fun v => n (either.right v)⟩)

def Costs (T : Palette P χ) (cap : IsCappedSurface S Shat) (x : ColouredPainting χ) (b : O) :=
  ∀ e ∈ trios x, ∃ d < Ω₃, cost cap d ≤ b ∧
    Nonempty (Meter (T.cut (.inr (x.φ e))) (insideRel χ) d)

theorem Costs.pull (p : Costs T cap x b) (f : Base P Q) : Costs (T.pull f) cap x b := by
  intro e t
  obtain ⟨d,u,l,⟨h⟩⟩ := p e t
  exact ⟨_,u,l,⟨h.pull f⟩⟩

theorem drop (c : Critical T) (cap : IsCappedSurface S Shat) (u : T.Allows s x) :
    ∃ b < Ω₃, Visible (internal b) (future s) ∧ Costs (T.pull (forgetState s)) cap x b := by
  have q : ∀ e : trios x, T.tri.on s (x.φ e) := fun e =>
    u.three _ e.2.1 e.2.2.1 e.2.2.2
  obtain ⟨d,v,w,h⟩ := c.ternary.finitely (Ω_pos _) _ q
  have l : Hessenberg.plus 1 d < Ω₃ := plus_small _ (one_lt_k 2) v
  have k := reserve_sharp l (difficulty Shat)
  refine ⟨cost cap (Hessenberg.plus 1 d),k,internal_visible (fun t => reserve_name _
    (controlled (Hull.one (Ω_pos _)) (w.mono le_rfl (P.grow t.property)))) k.le,?_⟩
  intro e t
  have a := (plus_right 1).monotone (h ⟨e,t⟩)
  exact ⟨_,a.trans_lt l,(reserve_strict _).monotone a,⟨c.residualMeter (q ⟨e,t⟩)⟩⟩

#print axioms drop

end Critical

end Paint

end
end SCG.GMT
