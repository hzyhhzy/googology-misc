import HardyGM.FlexAnnotate
import HardyGM.FlexSide
import GM.MarkedSurface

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
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

variable {X₀ : GradedSurface} {S : Type} [TopologicalSpace S]
  {C : CuffParam X₀.S} {R : Patchwork Ω α β} {B : Side X₀ C R}
  {Γ : I → GM20.Painting S} {φ : I → Set S → Ω}
  {g : ℕ → ℕ} {N : ℕ}

def Stock.paint (T : Stock P A) : Stock P (colour A) :=
  T.pool.attach (Flex.padded T.main) (fun x => padPrice T.price x + 9)

theorem Funds.paint (a : Funds T w c M i) (v : Shown P M w.start c) (l : j ≤ w.top)
    (eq : T.price = T.toll) (t : 1 ≤ c) : Funds T.paint w c M (i+3) :=
  ((a.pool v l eq).up (Nat.le_succ _)).attach v l (pad_paid a.paid v l t)

theorem pigment {t v : ℕ} (d : 0 < v) (z : ℕ) (eq : T.price = T.toll)
    (x : Pair Ω (WithBot Ω)) (h : (paints (T.full t v) (T.live t v)).on s x) :
    (T.paint.full t (weight z*v)).on s x := by
  have y := weight_pad d z
  cases x with
  | inl x =>
    change (T.full t v).on s x ∨ (T.live t v).on s x at h
    refine ⟨Or.imp And.left And.left h,?_⟩
    change T.price (t,x) + 5 + 5 ≤ weight z*v
    have b : T.price (t,x) ≤ v := h.elim (fun m => m.2) (fun m => eq.symm ▸ m.2)
    omega
  | inr x =>
    have a : (permit (Flex.padded T.main) (padPrice T.price) t v).on s x := pad_in.mpr h
    refine ⟨a.1,?_⟩
    change padPrice T.price (t,x) + 9 + 5 ≤ weight z*v
    have := a.2
    omega

theorem painted {t v : ℕ} (d : 0 < v) (z : ℕ) (eq : T.price = T.toll)
    {R : Patchwork (Pair Ω (WithBot Ω)) α β} {B : Side X₀ C R}
    (u : Siding.Scheme (paints (T.full t v) (T.live t v))
      (Marked.line (T.live t v) (WithBot Ω)) s n (pin Ω) B) :
    Siding.Scheme (T.paint.full t (weight z*v)) (T.paint.live t (weight z*v))
      s n (pin Ω) B := by
  refine ⟨fun _ h => pigment d z eq _ (u.all _ h),?_,u.rare⟩
  intro g k i
  refine (u.inner _ k i).imp id ?_
  rintro ⟨t',x,a,_,e⟩
  exact ⟨t',live_left.mpr ⟨_,⟨a.1,a.2.trans ((Nat.le_add_right ..).trans
    (weight_pad d z))⟩,e.symm⟩⟩

#print axioms Funds.paint
#print axioms painted

end Flex
end
end SCG.Hardy
