import HardyGM.BareWallet

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Set TreesOf Costs PaintCost
namespace BareRate
variable {S I Ω : Type} [Preorder Ω] [TopologicalSpace S]
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {Γ Γ' : GM19.Painting S} {A : Motion Ω} {q₀ : Ω} {w : Lane} {m : ℕ}
  {Y U : Family P (Stamped Ω)} {value h₀ : Stamped Ω → ℕ}
  {D : Family P I} {time L z : I → ℕ} {F : Fare}

open Wallet
variable [WellQuasiOrderedLE Ω]
namespace Funding
variable (bill : Funding Y U q₀ value h₀ M w c i a)
include bill

theorem allows {t Z : ℕ} {x : ColouredPainting (thinScheme hS hc Φ q₀)}
    (u : (focus (permit Y value t Z) (permit U h₀ t Z) hS hc Φ q₀).Allows s x) :
    ((wallet Y U q₀ hS hc Φ value h₀).labels t (Z+19)).Allows s x := by
  refine ⟨?_,?_,?_⟩
  · intro e m k p
    obtain h := u.two e m k p
    let y := x.φ e
    change y = (q₀,1) ∨ (Y.on s (t,y.1) ∧ value (t,y.1) ≤ Z) ∧ q₀ ≤ y.1 ∧ y.2 = 3 at h
    change (y = (q₀,1) ∨ Y.on s (t,y.1) ∧ q₀ ≤ y.1 ∧ y.2 = 3) ∧
      fare₂ q₀ value (t,y.1)+14+5 ≤ Z+19
    rcases h with h|⟨⟨b,c⟩,r⟩
    · refine ⟨Or.inl h,?_⟩
      rw [h,fare₂,ite_eq_left rfl]
      omega
    refine ⟨Or.inr ⟨b,r⟩,?_⟩
    unfold fare₂
    split <;> omega
  · intro e m k p
    have u := u.three e m k p
    let y := x.φ e
    change ((U.on s (t,y.1) ∧ h₀ (t,y.1) ≤ Z) ∨
      (Y.on s (t,y.1) ∧ value (t,y.1) ≤ Z) ∧ q₀ ≤ y.1) ∧ y.2 = 4 at u
    change ((U.on s (t,y.1) ∨ Y.on s (t,y.1) ∧ q₀ ≤ y.1) ∧ y.2 = 4) ∧
      fare₃ q₀ value h₀ (t,y.1)+14+5 ≤ Z+19
    rcases u with ⟨⟨b,c⟩|⟨⟨b,c⟩,d⟩,r⟩
    · refine ⟨⟨Or.inl b,r⟩,?_⟩
      rw [fare₃,ite_eq_right (bill.apart _ _ b)]
      omega
    refine ⟨⟨Or.inr ⟨b,d⟩,r⟩,?_⟩
    rw [fare₃,ite_eq_left d]
    omega
  intro e m i d
  have r := u.long e m i d
  let y := x.φ e
  change (Y.on s (t,y.1) ∧ value (t,y.1) ≤ Z) ∨ y.1 = q₀ at r
  change (Y.on s (t,y.1) ∨ y.1 = q₀) ∧ fare₂ q₀ value (t,y.1)+14 ≤ Z+19
  rcases r with ⟨b,h⟩|r
  · refine ⟨.inl b,?_⟩
    unfold fare₂
    split <;> omega
  refine ⟨.inr r,?_⟩
  rw [fare₂,ite_eq_left r]
  omega

theorem fixed (o : IsOrientableSurface S) :
    Stamp true (upright (QuasiOrder.labelOrder Ω)) (wallet Y U q₀ hS hc Φ value h₀)
      (markers q₀) M (snapshot w c (i+4)) := by
  refine ⟨bill.sponsor,?_,bill.basis,⟨rfl,o⟩⟩
  rintro (x|x) _ <;> exact mem_univ _

theorem mobile (a' : A.Compatible (· ≤ ·))
    (h : ∀ t v, Paint.Bare.Action A (permit U h₀ t v) q₀) :
    Stamp false (axis a') (wallet Y U q₀ hS hc Φ value h₀)
      (markers q₀) M (snapshot w c (i+4)) := by
  refine ⟨bill.sponsor,?_,bill.basis,⟨?_,?_,?_⟩⟩
  · rintro (x|x) _ <;> exact mem_univ _
  · rintro t L s x ⟨⟨u,v⟩,l⟩ k
    have y : U.on s (t,x.1) :=
      Or.resolve_right u (fun m => (h t L).rigid ((a' _ _ m.2).1.mpr k))
    change fare₃ q₀ value h₀ (t,x.1)+14+5 ≤ L at l
    rw [fare₃,ite_eq_right (bill.apart _ _ y)] at l
    obtain ⟨p,f,z,b⟩ := (h t (h₀ (t,x.1))).swap s x.1 ⟨y,le_rfl⟩
    refine ⟨p,f,⟨Or.inl z,v⟩,?_⟩
    change fare₃ q₀ value h₀ (t,A.act p x.1)+14+5 ≤ L
    rw [fare₃,ite_eq_right (bill.apart _ _ z)]
    omega
  · simp only [markers,List.mem_cons,List.not_mem_nil,Sum.inr.injEq,reduceCtorEq,
      false_or,or_false]
    rintro x rfl
    exact (h 0 0).rigid
  rintro t L s x ⟨⟨g,_⟩,m⟩
  have k := survive (Y := raw Y t) (H := raw U t) (q := q₀) (hS := hS) (hc := hc) (Φ := Φ)
    (x := x) (s := s) ⟨g,m⟩
  exact (h t (h₀ (t,x.1))).live _ _ ⟨k.1,le_rfl⟩

end Funding
end BareRate
#print axioms BareRate.Funding.mobile

end
end SCG.Hardy
