import HardyGM.FlexAttach
import HardyGM.FlexTicket
import GM.SideMeter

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

def cellCount (K : ℕ) :=
  let q := 2^(K*K)
  2*(q*(q*(q*(q*2^(2^K*q)))))

theorem cell_count (K : ℕ) : Nat.card (CellCode K) = cellCount K := by
  have h : Nat.card Prop = 2 := by simp [Nat.card_eq_fintype_card]
  simp only [CellCode,Nat.card_prod,WidthCost.set_card,Nat.card_fin,h,cellCount]

theorem cell_tame : Tame cellCount := by
  have q := (Tame.var.mul Tame.var).exp
  exact (Tame.const 2).mul (q.mul (q.mul (q.mul (q.mul (Tame.var.exp.mul q).exp))))

def borderLabels (Y : Family P (Stamped Ω)) (K : ℕ) :
    Family P (Stamped (Ω × GM20.Discrete (CellCode K))) where
  on s x := Y.on s (x.1,x.2.1)
  grow u b := Y.grow u b

def borderCost (value : Stamped Ω → ℕ) (x : Stamped (Ω × GM20.Discrete (CellCode m))) :=
  max 4 (value (x.1,x.2.1)) + 8

theorem border_paid (v : Shown P M w.start c) (l : j ≤ w.top) (p : cellCount m ≤ c)
    (y : Posted w c Y (Stamped.rel (· ≤ ·)) M i value) :
    Posted w c (borderLabels Y m) (Stamped.rel (· ≤ ·)) M (i+2) (borderCost value) := by
  have : Finite (GM20.Discrete (CellCode m)) := (inferInstance : Finite (CellCode m))
  let _ := Fintype.ofFinite (GM20.Discrete (CellCode m))
  have z : Fintype.card (GM20.Discrete (CellCode m)) ≤ c := by
    rw [← Nat.card_eq_fintype_card]
    exact (cell_count m).le.trans p
  have a := Posted.finite (i := i) v l z (allOf P _) Eq (fun _ => rfl)
  refine (Posted.product v l a (Posted.up y (Nat.le_succ _))).rename
    (fun x => (x.2.2,x.1,x.2.1)) (fun _ _ d => ⟨trivial,d⟩)
    (fun _ _ _ => le_rfl) ?_
  rintro s x y _ _ ⟨a,b⟩
  exact Or.imp (fun h => ⟨h,a⟩) id b

def Stock.border (T : Stock P A) (K : ℕ) : Stock P (Siding.Axis A K) :=
  T.attach (borderLabels T.main K) (borderCost T.price)

theorem Funds.border (u : Funds T w c M i) (v : Shown P M w.start c)
    (l : j ≤ w.top) (p : cellCount m ≤ c) :
    Funds (T.border m) w c M (i+3) :=
  (u.up (Nat.le_add_right ..)).attach v l (border_paid v l p u.paid)

#print axioms Funds.border
#print axioms cell_tame

end Flex
end
end SCG.Hardy
