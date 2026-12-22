import HardyGM.FlexBudgetTag
import HardyGM.FlexPad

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

def unprice (x : Stamped (Tagged Ω)) : Stamped Ω := (x.1,x.2.out)

def priced (Y : Family P (Stamped Ω)) (value : Stamped Ω → ℕ) :
    Family P (Stamped (Tagged Ω)) where
  on s x := Y.on s (unprice x) ∧ value (unprice x) ≤ x.2.fee
  grow e u := ⟨Y.grow e u.1,u.2⟩

def Stock.annotate (T : Stock P A) : Stock P (move A) :=
  ⟨priced T.main T.price,priced T.hot T.toll,fun x => x.2.fee,fun x => x.2.fee⟩

theorem Funds.annotate (a : Funds T w c M i) :
    Funds T.annotate w c M i := by
  obtain ⟨b,u,v⟩ := a.meter
  refine ⟨a.stage,move_compat a.compat,
    a.paid.rename unprice (fun _ _ d => d.1) (fun _ _ d => d.2) (fun _ _ _ _ _ h => h),
    ⟨b,u,v.rename unprice (fun _ _ d => d.1) (fun _ _ d => d.2) (fun _ _ _ _ _ h => h)⟩,?_,?_⟩
  · rintro t l s x ⟨d,_⟩
    exact a.active _ x.fee s x.out d
  rintro t l s x ⟨d,k⟩
  obtain ⟨p,j,h⟩ := a.flip _ x.fee s x.out d
  exact ⟨p,j,h,k⟩

theorem good_tag {t v : ℕ} {R : Patchwork Ω α β} {J : Set β}
    (a : T.good s t v R J) : T.annotate.good s t v (atFee R v) J := by
  refine ⟨fun e d => ⟨a.1 e d,le_rfl⟩,?_⟩
  intro e d
  obtain ⟨p,y⟩ := a.2 _ d
  exact ⟨p,y,le_rfl⟩

theorem untag_match {R S : Patchwork Ω α β} {J : Set β}
    (h : matchOn (move A) J (atFee R m) (atFee S n)) :
    matchOn A J R S := by
  obtain ⟨t,b,v,g,z⟩ := h
  exact ⟨t,b,v,g,realizable_transfer z ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩ z.1.φ_le z.1.roots_length z.1.roots_mem⟩

def Stock.pool (T : Stock P A) : Stock P A :=
  ⟨Marked.extra T.main T.hot,T.hot,fun x => T.price x+5,T.toll⟩

theorem Funds.pool (a : Funds T w c M i) (v : Shown P M w.start c) (l : j ≤ w.top)
    (eq : T.price = T.toll) : Funds T.pool w c M (i+1) := by
  obtain ⟨b,u,r⟩ := a.meter
  have y : Posted w c T.hot (Stamped.rel (· ≤ ·)) M i T.toll :=
    r.priced.enlarge (w.largeAt _) (Nat.zero_le _)
  have h := a.up (Nat.le_succ i)
  refine ⟨h.stage,a.compat,?_,a.meter,a.active,a.flip⟩
  exact Posted.alternative v l a.paid y (fun _ _ d => d) (fun _ => le_rfl)
    (fun _ => by unfold Stock.pool; simp only [eq]; exact le_rfl)

#print axioms Funds.pool
#print axioms Funds.annotate

end Flex
end
end SCG.Hardy
