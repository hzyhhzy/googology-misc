import HardyGM.BareTag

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

def raw (Y : Family P (Stamped Ω)) (t : ℕ) : Family P Ω where
  on s x := Y.on s (t,x)
  grow e a := Y.grow e a

variable [WellQuasiOrderedLE Ω]

def wallet (Y U : Family P (Stamped Ω)) (q : Ω) (hS : IsSurface S) (hc : ConnectedSpace S)
    (Φ : GM19.Frame S) (value h : Stamped Ω → ℕ) : Wallet P (thinScheme hS hc Φ q) where
  main := {
    on s z := (focus (raw Y z.1) (raw U z.1) hS hc Φ q).main.on s z.2
    grow := by
      intro _ _ z e u
      exact (focus (raw Y z.1) (raw U z.1) hS hc Φ q).main.grow e u }
  rim _ := colours (any Y q)
  value := fun z => sumPrice (fee (fare₂ q value)) (fee (fare₃ q value h)) (Wallet.untag z)
  rate _ := fee (fare₂ q value)

namespace Funding
variable (bill : Funding Y U q₀ value h₀ M w c i a)
include bill

theorem sponsor :
    Sponsor (wallet Y U q₀ hS hc Φ value h₀) M (snapshot w c (i+4)) := by
  have q := bill.labels bill.base
  have z := bill.labels bill.choice
  refine ⟨bill.high.trans (w.monotone (Nat.le_add_right ..)),?_,?_⟩
  · refine (Posted.sum bill.seen bill.room q z).rename Wallet.untag ?_ ?_
      (fun _ _ _ _ _ e => Wallet.back e)
    · rintro s ⟨t,x|x⟩ m
      · rcases m with rfl|m
        · exact Or.inr rfl
        exact Or.inl m.1
      exact m.1
    exact fun _ _ _ => le_rfl
  intro r
  have n : r.val ∉ Φ.shortSides := fun h => h.2 r.property.2
  change Priced _ (Stamped.rel (if r.val ∈ Φ.shortSides then
    QuasiOrder.pointOrder (q₀,(5 : Fin 6)) else QuasiOrder.labelOrder Ω).le) _ _ _ _
  rw [ite_eq_right n]
  exact Posted.up q (Nat.le_succ _)

theorem basis :
    Basis ((wallet Y U q₀ hS hc Φ value h₀).resting (markers q₀)) M := by
  let W := (wallet Y U q₀ hS hc Φ value h₀).resting (markers q₀)
  have left : ∀ s x, W.binary.on s x → x.2 = (q₀,1) :=
    fun _ x p => auxiliary (Y := raw Y x.1) (H := raw U x.1) (hS := hS) (hc := hc) (Φ := Φ) p
  have right : ∀ s x, W.ternary.on s x → U.on s (x.1,x.2.1) ∧ x.2.2 = 4 :=
    fun _ x p => survive (Y := raw Y x.1) (H := raw U x.1) (hS := hS) (hc := hc) (Φ := Φ) p
  constructor
  · intro s t x y p q
    rw [left _ _ p,left _ _ q]
    exact ⟨le_rfl,rfl⟩
  refine ⟨a,bill.small,bill.meter.rename (fun x => (x.1,x.2.1))
    (fun _ _ p => (right _ _ p).1) ?_ ?_⟩
  · intro s x p
    change h₀ (x.1,x.2.1) ≤ fare₃ q₀ value h₀ (x.1,x.2.1)+14+5
    rw [fare₃,ite_eq_right (bill.apart _ _ (right _ _ p).1)]
    omega
  intro s x y p q r
  exact Stamped.intro fun k => ⟨Stamped.value r k,(right _ _ p).2.trans (right _ _ q).2.symm⟩

end Funding
end BareRate
#print axioms BareRate.Funding.basis

end
end SCG.Hardy
