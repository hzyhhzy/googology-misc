import HardyGM.FlexAttach
import HardyGM.FlexUnion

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

variable {Z : Family P (Stamped Φ)} {price : Stamped Φ → ℕ}
    {B : I → Family P Φ}

theorem joined_good {s : P.Pt} {B : Family P Φ} {R : Patchwork (Pair Ω Φ) α β}
    {t v l : ℕ} {J : Set β} (p : 0 < v)
    (m : ∀ y, B.on s y → Z.on s (t,y) ∧ price (t,y)+5 ≤ weight l*v)
    (u : Marked.Valid (A.plus Φ) (Marked.join (T.full t v) B) (Marked.line (T.live t v) Φ)
      s R J) : (T.attach Z price).good s t (weight l*v) R J := by
  have b := weight_pad p l
  constructor
  · intro e d
    have g := u.1 _ d
    generalize R.φ e = x at g ⊢
    cases x with
    | inl y =>
      have a : (T.full t v).on s y := g
      exact ⟨a.1,(Nat.add_le_add a.2 (by decide : 5 ≤ 100)).trans b⟩
    | inr y => exact m _ g
  intro e d
  obtain ⟨p,x,y,_,a⟩ := u.2 _ d
  exact ⟨p,live_left.mpr ⟨_,⟨y.1,y.2.trans ((Nat.le_add_right ..).trans b)⟩,a.symm⟩⟩

theorem Test.join [WellQuasiOrderedLE Ω] [WellQuasiOrderedLE Φ] {R : I → I → Prop}
    (u : Test 𝓕 k n F) (l : k ≤ c) (v : Ready (Flex.bump k F) P M w c)
    (a : Funds T w c M i) (d : Clocked k (Flex.bump k F) w D time L z)
    (b : Posted w c Z (Stamped.rel (· ≤ ·)) M (i+e) price) (t : e ≤ k+11)
    (B : I → Family P Φ)
    (p : ∀ s x, D.on s x → ∀ y, (B x).on s y → Z.on s (time x,y) ∧
      price (time x,y)+5 ≤ weight (z x)*L x)
    (q : I → Patchwork (Pair Ω Φ) α β → Set β → Prop)
    (enter : ∀ s x, D.on s x → ∃ X J, Marked.Fits (𝓕 (z x)) n X J ∧
      Marked.Valid (A.plus Φ) (Marked.join (T.full (time x) (L x)) (B x))
        (Marked.line (T.live (time x) (L x)) Φ) s X J ∧ q x X J)
    (back : ∀ x y X W J K, q x X J → q y W K → matchOn (A.plus Φ) J X W → R x y) :
    Posted w c D (Records R time) M (i+(Flex.bump k F).steps)
      (fun x => (Flex.bump k F).gain (z x)*L x) := by
  haveI : WellQuasiOrderedLE (Pair Ω Φ) :=
    wqo_disjointUnion (inferInstance : WellQuasiOrderedLE Ω) inferInstance
  have j' := (a.up (Nat.le_add_right i e)).attach v.seen ((Nat.le_succ _).trans (enough v)) b
  rw [Nat.add_assoc] at j'
  refine u.change l v d j' (by omega) q ?_ back
  intro s x m
  obtain ⟨X,J,f,h,g⟩ := enter _ _ m
  exact ⟨X,J,f,joined_good (d.pos _) (p _ _ m) h,g⟩

#print axioms Test.join

end Flex
end
end SCG.Hardy
