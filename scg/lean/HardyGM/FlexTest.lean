import HardyGM.FlexCost
import GM.MarkedShell

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}

structure Stock (P : Frame j) {Ω : Type} [Preorder Ω] (_ : Motion Ω) where
  main : Family P (Stamped Ω)
  hot : Family P (Stamped Ω)
  price : Stamped Ω → ℕ
  toll : Stamped Ω → ℕ

variable {T : Stock P A}

def Stock.full (T : Stock P A) := permit T.main T.price
def Stock.live (T : Stock P A) := permit T.hot T.toll

structure Funds (T : Stock P A) (w : Lane) (c : ℕ) (M : P.Pt → ℕ) (i : ℕ) : Prop where
  stage : apex ≤ w.step i
  compat : A.Compatible (· ≤ ·)
  paid : Posted w c T.main (Stamped.rel (· ≤ ·)) M i T.price
  meter : ∃ a ≤ Ω₃, Metered T.hot (Stamped.rel (· ≤ ·)) M 0 T.toll a
  active : ∀ t v s x, (T.live t v).on s x → A.active x
  flip : ∀ t v s x, (T.live t v).on s x →
    ∃ p, Paint.Pivot.Flip p ∧ (T.live t v).on s (A.act p x)

structure Clocked (k : ℕ) (F : Fare) (w : Lane) (D : Family P I) (time L z : I → ℕ) : Prop where
  size : OrderedSize time z
  pos : ∀ x, 0 < L x
  start : ∀ s x, D.on s x → F.initial w.top ≤ z x
  large : ∀ s x, D.on s x → k ≤ z x

def Stock.good (T : Stock P A) (s : P.Pt) (t v : ℕ) (R : Patchwork Ω α β) (J : Set β) :=
  Marked.Valid A (T.full t v) (T.live t v) s R J

/-- The class can depend on the original size bound. Intermediate
representatives remain charged to the same source object. -/
structure Test (𝓕 : ℕ → Set (Form α β)) (k n : ℕ) (F : Fare) : Prop where
  pay : ∀ {j : ℕ} {P : Frame j} {Ω I : Type} [Preorder Ω] [WellQuasiOrderedLE Ω]
    {A : Motion Ω} {T : Stock P A} {D : Family P I} {M : P.Pt → ℕ}
    {w : Lane} {c i : ℕ} {time L z : I → ℕ},
    k ≤ c → Ready F P M w c → Funds T w c M i → Clocked k F w D time L z →
    ∀ (H : I → Patchwork Ω α β) (J : I → Set β),
    (∀ s x, D.on s x → T.good s (time x) (L x) (H x) (J x)) →
    (∀ s x, D.on s x → Marked.Fits (𝓕 (z x)) n (H x) (J x)) →
    Posted w c D (Records (matching A H J) time) M (i+F.steps)
      (fun x => F.gain (z x)*L x)

theorem Clocked.prior (u : Clocked k (bump k F) w D time L z) :
    Clocked k F w D time L z := ⟨u.size,u.pos,u.start,u.large⟩

theorem Clocked.restrict (u : Clocked k F w D time L z) (p : I → Prop) :
    Clocked k F w (D.subset p) time L z :=
  ⟨u.size,u.pos,fun _ _ e => u.start _ _ e.1,fun _ _ e => u.large _ _ e.1⟩

theorem Funds.up (b : Funds T w c M i) (u : i ≤ n) : Funds T w c M n :=
  ⟨b.stage.trans (w.monotone u),b.compat,Posted.up b.paid u,b.meter,b.active,b.flip⟩

theorem Test.mono (h : Test 𝓕 k n F) (a : ∀ z, 𝓗 z ⊆ 𝓕 z) : Test 𝓗 k n F := by
  constructor
  intro j P Ω I o w A T D M l c i time L z d v f b H J u t
  apply h.pay d v f b H J u
  intro s x p
  obtain ⟨g,m,r⟩ := t _ _ p
  exact ⟨g,a _ m,r⟩

theorem Test.fewer (h : Test 𝓕 k n F) (l : m ≤ n) : Test 𝓕 k m F := by
  constructor
  intro j P Ω I o w A T D M a c i time L z d v f b H J u t
  apply h.pay d v f b H J u
  intro s x p
  obtain ⟨g,m,r,b,e⟩ := t _ _ p
  exact ⟨g,m,r,b,e.trans l⟩

theorem Test.bump (h : Test 𝓕 k n F) : Test 𝓕 k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M a c i time L z d v f b H J u t
  exact Posted.grow (h.pay d (earlier v) f b.prior H J u t)
    (Nat.add_le_add_left (Nat.le_add_right ..) _)
    (fun x => (Nat.le_add_right ..).trans (surplus F (b.pos x) _))

#print axioms Test.bump

end Flex
end
end SCG.Hardy
