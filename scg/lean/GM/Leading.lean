import GM.Critical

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

def binaryOnly (T : Palette P χ) : Palette P χ :=
  ⟨T.main.subset (fun z => ∃ i, z = .inl i),T.rim⟩

def binary_account (c : Critical T) (m : Account T d) : Account (binaryOnly T) 1 where
  main := Meter.unit (by
    rintro s _ _ ⟨a,i,rfl⟩ ⟨b,t,rfl⟩
    exact either.left (c.binary s s _ _ a b))
  slots := m.slots
  rim := m.rim

theorem without_three (c : Critical T) (m : Account T d)
    (cap : IsCappedSurface S Shat) (p : Together A) :
    Ranked ((T.accepted A).subset (fun y => ¬(trios y).Nonempty)) linear apex := by
  have h := rules.paid (c.binary_account m) cap ((one_lt_k 2).trans Ω₃_lt_Λ) p
  obtain ⟨g⟩ := h.underTop (reserve_sharp (one_lt_k 2) _)
  refine ⟨g.map id ?_ (fun _ _ _ _ _ h => h)⟩
  rintro s y ⟨⟨a,b⟩,k⟩
  exact ⟨a,fun e i t u => ⟨b.two e i t u,_,rfl⟩,
    fun e i t u => (k ⟨e,i,t,u⟩).elim,b.long⟩

variable [T2Space S] [T2Space Shat] [Infinite α] {hd : χ.IsDisjoint}

def Perimeter (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ) :=
  ∀ n, 8 ≤ n → Even n → ∀ ω, (∀ t ∈ χ.Φ.longSides, IsBorderLabels x t (ω t)) →
    Four b0 cap hd F x n (5 ^ (2*x.Γ.E.ncard+2)*n) ω

theorem select (cl : IsPaintingClass χ A)
    (w : Perimeter (internal b) cap hd (T.accepted A) x)
    (e : b < Ω₃) (u : Costs T cap x b) :
    Selected (internal b) cap hd (T.accepted A) x := by
  intro n hn en ω k
  refine ⟨w n hn en ω k,?_⟩
  intro f t
  obtain ⟨a,l,g,⟨r⟩⟩ := u f t
  have h : Sum.inr (x.φ f) ∈ marks x := Or.inr ⟨f,t,rfl⟩
  refine Rim.repair hd cl (Rim.legal_mark h) r (d' := Ω₃)
    (fun a _ => ordinary a) (l.trans Ω₃_lt_Λ) (g.trans_lt e) (internal_mono g)
    (Or.inr ⟨rfl,x.internal_3_mem f t.1 t.2.1 t.2.2⟩) _ n (by omega)

def UpTo (m : Account T d) (cap : IsCappedSurface S Shat) :=
  ticket highCharge j (m.level cap)

structure Available (hd : χ.IsDisjoint) (m : Account T d) (cap : IsCappedSurface S Shat)
    (A : Set (ColouredPainting χ)) : Prop where
  low : ∀ {Q : SCG.Upper.Frame (j+1)} (f : Base P Q), Imports f (UpTo m cap) →
    ∀ {b}, b < Ω₃ → Visible (internal b) Q → Low (internal b) cap ((T.pull f).accepted A)
  rest : ∀ s x, x ∈ A → T.Allows s x →
    ∀ {Q : SCG.Upper.Frame (j+1)} (f : Base (future s) Q), Imports f (UpTo m cap) →
    ∀ {b}, b < Ω₃ → Visible (internal b) Q →
      Low (internal b) cap (((T.pull (forgetState s)).pull f).accepted A) ∧
      Perimeter (internal b) cap hd (((T.pull (forgetState s)).pull f).accepted A) x

theorem below_three : Λ + Λ ≤ highCharge.start := by
  rw [← internal_top]
  exact large_internal (Ω_pos _) Ω₃_lt_Λ.le

omit [T2Space S] [T2Space Shat] [Infinite α] in
theorem start_three (m : Account T d) (cap : IsCappedSurface S Shat) :
    (internal Ω₃).start ≤ UpTo m cap := by
  rw [internal_top]
  exact le_self_add

#print axioms select
#print axioms without_three
end Critical

end Paint

end
end SCG.GMT
