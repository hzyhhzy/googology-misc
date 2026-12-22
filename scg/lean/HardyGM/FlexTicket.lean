import HardyGM.FlexJoin
import HardyGM.WidthTags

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

def codeCount (m : ℕ) := 2 * (2^m * (2^(m*m) * 2^(2^m * 2^(m*m))))

theorem code_tame : Tame codeCount :=
  (Tame.const 2).mul (Tame.var.exp.mul ((Tame.var.mul Tame.var).exp.mul
    (Tame.var.exp.mul (Tame.var.mul Tame.var).exp).exp))

theorem code_card (m : ℕ) : Nat.card (EdgeCode m) = codeCount m := by
  have h : Nat.card Prop = 2 := by simp [Nat.card_eq_fintype_card]
  simp only [EdgeCode,Nat.card_prod,WidthCost.set_card,Nat.card_fin,h,codeCount]

theorem code_mono : Monotone codeCount := by
  intro x y v
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) v
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul v v)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.mul_le_mul b
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul h b))))

def tagged (Y : Family P (Stamped Ω)) (m : ℕ) : Family P (Stamped (Marked.Tag Ω m)) where
  on s x := Y.on s (x.1,x.2.2)
  grow u b := Y.grow u b

def tagCost (value : Stamped Ω → ℕ) (x : Stamped (Marked.Tag Ω m)) :=
  max 4 (value (x.1,x.2.2)) + 8

theorem tag_paid (v : Shown P M w.start c) (l : j ≤ w.top) (p : codeCount m ≤ c)
    (y : Posted w c Y (Stamped.rel (· ≤ ·)) M i value) :
    Posted w c (tagged Y m) (Stamped.rel (· ≤ ·)) M (i+2) (tagCost value) := by
  have : Finite (GM20.Discrete (EdgeCode m)) := (inferInstance : Finite (EdgeCode m))
  let _ := Fintype.ofFinite (GM20.Discrete (EdgeCode m))
  have z : Fintype.card (GM20.Discrete (EdgeCode m)) ≤ c := by
    rw [← Nat.card_eq_fintype_card]
    exact (code_card m).le.trans p
  have a := Posted.finite (i := i) v l z (allOf P _) Eq (fun _ => rfl)
  refine (Posted.product v l a (Posted.up y (Nat.le_succ _))).rename
    (fun x => (x.2.1,x.1,x.2.2)) (fun _ _ d => ⟨trivial,d⟩)
    (fun _ _ _ => le_rfl) ?_
  rintro s x y _ _ ⟨a,b⟩
  exact Or.imp (fun h => ⟨a,h⟩) id b

theorem Test.ticket [WellQuasiOrderedLE Ω] {R : I → I → Prop}
    (u : Test 𝓕 k n F) (l : k ≤ c) (v : Ready (Flex.bump k F) P M w c)
    (a : Funds T w c M i) (d : Clocked k (Flex.bump k F) w D time L z)
    (l₀ : codeCount m ≤ k)
    (q : I → Patchwork (StepLabel Ω m) α β → Set β → Prop)
    (enter : ∀ s x, D.on s x → ∃ X J, Marked.Fits (𝓕 (z x)) n X J ∧
      Marked.Valid (A.plus (Marked.Tag Ω m))
        (Marked.join (T.full (time x) (L x)) (Marked.tickets (T.full (time x) (L x)) m))
        (Marked.line (T.live (time x) (L x)) (Marked.Tag Ω m)) s X J ∧ q x X J)
    (back : ∀ x y X W J K, q x X J → q y W K →
      matchOn (A.plus (Marked.Tag Ω m)) J X W → R x y) :
    Posted w c D (Records R time) M (i+(Flex.bump k F).steps)
      (fun x => (Flex.bump k F).gain (z x)*L x) := by
  have : WellQuasiOrderedLE (Marked.Tag Ω m) := by
    have : Finite (GM20.Discrete (EdgeCode m)) := (inferInstance : Finite (EdgeCode m))
    have := wqo_discrete (EdgeCode m)
    infer_instance
  have b := tag_paid v.seen ((Nat.le_succ _).trans (enough v)) (l₀.trans l) a.paid
  refine u.join l v a d b (by omega) (fun x => Marked.tickets (T.full (time x) (L x)) m)
    ?_ q enter back
  intro s x e y r
  refine ⟨r.2.1,?_⟩
  have l := weight_pad (d.pos x) (z x)
  have v : T.price (time x,y.2) ≤ L x := r.2.2
  change max 4 (T.price (time x,y.2))+8+5 ≤ weight (z x)*L x
  omega

#print axioms code_card
#print axioms Test.ticket

end Flex
end
end SCG.Hardy
