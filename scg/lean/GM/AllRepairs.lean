import GM.Ordinary
import GM.Low
import GM.RepRepair
import GM.DistRepair
import GM.FreeRepair
import GM.SidePlace
import GM.InsideRepair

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

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [T2Space Shat] {hd : χ.IsDisjoint}
  {F : Family P (ColouredPainting χ)} {test : TangleDatum cap χ → Prop}
open Topology GM11

variable {a b : O}

omit [T2Space S] in
theorem pick_mark {e : Set S} (h : e ∈ x.Γ.E) (i : Painting.IsInternal e) :
    ∃ q ∈ marks x, Rim.label q = x.φ e ∧
      (((tilde e).ncard = 2 ∧ Rim.label q ∈ χ.Ω2.E) ∨
       ((tilde e).ncard = 3 ∧ Rim.label q ∈ χ.Ω3.E)) := by
  rcases x.Γ.edge_shape e h with ⟨w,_⟩|⟨w,_⟩
  · exact ⟨.inl _,Or.inl ⟨_,⟨h,i,w⟩,rfl⟩,rfl,Or.inl ⟨w,x.internal_2_mem _ h i w⟩⟩
  exact ⟨.inr _,Or.inr ⟨_,⟨h,i,w⟩,rfl⟩,rfl,Or.inr ⟨w,x.internal_3_mem _ h i w⟩⟩

theorem inside_repair [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (k : BeforeCost a) (hb : b < a)
    (w : (internal b).start ≤ b0.start) (drop : Drops T cap x b)
    (n : ℕ) (hn : 4 ≤ n) {e : Set S} (h : e ∈ x.Γ.E) (i : Painting.IsInternal e) :
    Repair b0 hd (T.accepted A) (4*n*5^(2*x.Γ.E.ncard)+3)
      (internalFlaw (cap := cap) x.Γ.E.ncard n (tilde e).ncard (x.φ e)) := by
  obtain ⟨q,m,y,l⟩ := pick_mark h i
  obtain ⟨d,u,p,⟨v⟩⟩ := drop q m
  rw [← y]
  exact Rim.repair hd cl (Rim.legal_mark m) v k u (p.trans_lt hb)
    ((internal_mono p).trans w) l _ n hn

theorem all_after [Infinite α] (hd : χ.IsDisjoint) (cl : IsPaintingClass χ A)
    (ph : Phase m cap f) (v : Visible b0 Q) (hb : b < cost cap d)
    (w : (internal b).start ≤ b0.start) (u : Anchor T x) (drop : Drops T cap x b) :
    After b0 cap hd ((T.pull f).accepted A) x := by
  intro n hn _ ω h
  exact ⟨rep_repair ph v hd _,dist_repair ph v hd cl,free_repair ph v hd cl,
    fun t z => side_repair ph v hd cl u _ (by omega) z (h t z),
    fun _ j i => inside_repair hd cl ph.outer hb w (drop.pull f) _ (by omega) j i⟩

theorem after : RuleAfter := by
  intro j k P Q S Shat α _ _ _ _ _ χ cap T d m f A hd cl ph b hb v x _ u drop
  exact all_after hd cl ph v hb le_rfl u drop

theorem rules : Rules := ⟨low,after⟩

/-- Quantitative linear inflation theorem for oriented painting classes. -/
theorem ordinary (a : O) : AtCost a := rules.run a

omit [T2Space S] [T2Space Shat] in
theorem ordinary_sharp (m : Meter T.main (insideRel χ) d) (cap : IsCappedSurface S Shat)
    (u : d < Ω₃) (y : ∀ t, Paid highCharge (T.rim t) (χ.ΩS t.1).le)
    (g : Together A) : Paid highCharge (T.accepted A) linear :=
  rules.sharp m cap u y g

#print axioms ordinary
#print axioms ordinary_sharp

end Paint

end
end SCG.GMT
