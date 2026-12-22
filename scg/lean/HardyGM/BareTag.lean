import HardyGM.FullPage
import GM.ThinSharp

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

def any (Y : Family P (Stamped Ω)) (q : Ω) : Family P (Stamped Ω) where
  on s x := Y.on s x ∨ x.2 = q
  grow e a := a.imp_left (Y.grow e)

def selected (Y U : Family P (Stamped Ω)) (q : Ω) : Family P (Stamped Ω) where
  on s x := U.on s x ∨ Y.on s x ∧ q ≤ x.2
  grow e a := a.imp (U.grow e) (fun b => ⟨Y.grow e b.1,b.2⟩)

def fare₂ (q : Ω) (value : Stamped Ω → ℕ) (x : Stamped Ω) :=
  if x.2 = q then 0 else value x

def fare₃ (q : Ω) (value h : Stamped Ω → ℕ) (x : Stamped Ω) :=
  if q ≤ x.2 then value x else h x

def colours (Y : Family P (Stamped Ω)) : Family P (Stamped (Ω × Fin 6)) where
  on s x := Y.on s (x.1,x.2.1)
  grow e a := Y.grow e a

def fee (h : Stamped Ω → ℕ) (x : Stamped (Ω × Fin 6)) := h (x.1,x.2.1)+14

structure Funding (Y U : Family P (Stamped Ω)) (q : Ω) (value h : Stamped Ω → ℕ)
    (M : P.Pt → ℕ) (w : Lane) (c i : ℕ) (a : O) : Prop where
  seen : Shown P M w.start c
  room : j ≤ w.top
  money : 6 ≤ c
  high : apex ≤ w.step i
  paid : Posted w c Y (Stamped.rel (· ≤ ·)) M i value
  meter : Metered U (Stamped.rel (· ≤ ·)) M 0 h a
  small : a ≤ Ω₃
  apart : ∀ s x, U.on s x → ¬q ≤ x.2

namespace Funding

variable (bill : Funding Y U q₀ value h₀ M w c i a)
include bill

theorem base :
    Posted w c (any Y q₀) (Stamped.rel (· ≤ ·)) M (i+2) (fun z => fare₂ q₀ value z + 9) := by
  let X : Family P (Stamped Ω) := ⟨fun _ x => x.2 = q₀,fun _ h => h⟩
  have z : Posted w c X (Stamped.rel (· ≤ ·)) M (i+1) (fun _ => 4) := by
    refine (Posted.finite (i := i) bill.seen bill.room ?_ (allOf P Unit) Eq (fun _ => rfl)).rename
      (fun _ => ()) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl) ?_
    · simpa using (show 1 ≤ c from (by decide : 1 ≤ 6).trans bill.money)
    exact fun _ _ _ x y _ => Stamped.intro fun _ => le_of_eq (Eq.trans x (Eq.symm y))
  refine Posted.split bill.seen bill.room z (Posted.up bill.paid (Nat.le_succ _))
    (fun x => x.2 = q₀) ?_ ?_
  · exact fun _ _ _ h => ⟨h,Nat.le_add_left ..⟩
  intro s x e h
  exact ⟨e.resolve_right h,by rw [fare₂,ite_eq_right h];omega⟩

theorem choice :
    Posted w c (selected Y U q₀) (Stamped.rel (· ≤ ·)) M (i+2)
      (fun z => fare₃ q₀ value h₀ z + 9) := by
  have y : Posted w c U (Stamped.rel (· ≤ ·)) M i h₀ :=
    bill.meter.priced.enlarge (w.largeAt _) (Nat.zero_le _)
  refine Posted.up (Posted.split bill.seen bill.room bill.paid y (fun x => q₀ ≤ x.2) ?_ ?_) (Nat.le_succ _)
  · intro s x e h
    exact ⟨(e.resolve_left (fun r => bill.apart s x r h)).1,by rw [fare₃,ite_eq_left h];omega⟩
  intro s x e h
  exact ⟨e.resolve_right (fun y => h y.2),by rw [fare₃,ite_eq_right h];omega⟩

theorem labels {Z : Family P (Stamped Ω)} {f : Stamped Ω → ℕ}
    (u : Posted w c Z (Stamped.rel (· ≤ ·)) M (i+2) (fun z => f z + 9)) :
    Posted w c (colours Z) (Stamped.rel (QuasiOrder.labelOrder Ω).le) M (i+3) (fee f) := by
  let G := fun k : Fin 6 => (colours Z).subset (fun x => x.2.2 = k)
  have z : ∀ k, Posted w c (G k) (Stamped.rel (QuasiOrder.labelOrder Ω).le) M (i+2)
      (fun x => f (x.1,x.2.1)+9) := by
    intro k
    refine u.rename (fun x => (x.1,x.2.1)) (fun _ _ h => h.1) (fun _ _ _ => le_rfl) ?_
    intro s x y h m e
    exact Stamped.intro fun a => ⟨Stamped.value e a,h.2.trans m.2.symm⟩
  exact Posted.cover bill.seen bill.room (by simpa using bill.money : Nat.card (Fin 6) ≤ c)
    z (fun _ _ p => ⟨_,p,rfl⟩)

end Funding
end BareRate
#print axioms BareRate.Funding.labels

end
end SCG.Hardy
