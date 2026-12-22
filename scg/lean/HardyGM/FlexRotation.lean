import HardyGM.FlexBudgetTag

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

theorem rotated_paid (v : Shown P M w.start c) (l : j ≤ w.top) (p : Nat.card Spin ≤ c)
    (b : A.Compatible (· ≤ ·)) (y : Posted w c Y (Stamped.rel (· ≤ ·)) M i value) :
    Posted w c (rotated A Y value) (Stamped.rel (· ≤ ·)) M (i+2) rotationCost := by
  let _ := Fintype.ofFinite Spin
  have z : Fintype.card Spin ≤ c := by rwa [← Nat.card_eq_fintype_card]
  have r := Posted.finite (i := i) v l z (allOf P _) Eq (fun _ => rfl)
  refine (Posted.product v l r (Posted.up y (Nat.le_succ _))).represent
    (fun x u => x.1 = u.2.1 ∧ x.2.out = A.act u.1 u.2.2) ?_ ?_
  · rintro s x ⟨a,t,h,o,k⟩
    exact ⟨⟨t,x.1,a⟩,⟨trivial,h⟩,⟨rfl,o⟩,Nat.add_le_add_right (max_le_max le_rfl k) _⟩
  rintro x y ⟨u,t,a⟩ ⟨r,k,d⟩ ⟨l,q⟩ ⟨g,f⟩ ⟨e,h⟩
  change u = r at e
  subst r
  rcases h with h|h
  · left
    change x.2.out ≤ y.2.out
    rw [q,f]
    exact (b _ _ h).2 _
  right
  rw [l,g]
  exact h

structure Mobile (A : Motion Ω) (U : Family P (Stamped Ω)) (h : Stamped Ω → ℕ)
    (M : P.Pt → ℕ) : Prop where
  meter : ∃ a ≤ Ω₃, Metered U (Stamped.rel (· ≤ ·)) M 0 h a
  active : ∀ s x, U.on s x → A.active x.2
  flip : ∀ s x, U.on s x → ∃ p, Paint.Pivot.Flip p ∧
    U.on s (x.1,A.act p x.2) ∧ h (x.1,A.act p x.2) ≤ h x

theorem Mobile.pull (b : Mobile A U h M) (f : Base P Q)
    {N : Q.Pt → ℕ} (l : ∀ s, M (f.atP s) ≤ N s) : Mobile A (U.pull f) h N := by
  obtain ⟨a,y,u⟩ := b.meter
  exact ⟨⟨a,y,u.pull f l⟩,fun _ x => b.active _ x,fun _ x => b.flip _ x⟩

variable {Z : Family P (Stamped Φ)} {price : Stamped Φ → ℕ} {ι : Ω ↪o Φ}

def transfer (V : Motion Φ) (ι : Ω ↪o Φ) (Z : Family P (Stamped Φ))
    (price : Stamped Φ → ℕ) (U : Family P (Stamped Ω)) (h : Stamped Ω → ℕ) :
    Stock P (move V) :=
  ⟨rotated V Z price,drift U h ι,rotationCost,fun x => x.2.fee⟩

theorem Mobile.transfer (m : Mobile A U h M) (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : Nat.card Spin ≤ c) (r : apex ≤ w.step i)
    (b : V.Compatible (· ≤ ·)) (d : A.Extends V ι)
    (y : Posted w c Z (Stamped.rel (· ≤ ·)) M i price) :
    Funds (transfer V ι Z price U h) w c M (i+2) := by
  obtain ⟨a,k,t⟩ := m.meter
  refine ⟨r.trans (w.monotone (Nat.le_add_right ..)),move_compat b,
    rotated_paid v l p b y,⟨a,k,drift_meter ι t⟩,?_,?_⟩
  · rintro t v s x ⟨⟨u,z,e,_⟩,_⟩
    change V.active x.out
    change x.out = ι u at e
    rw [e]
    exact (d u).1.mpr (m.active _ _ z)
  rintro t v s x ⟨⟨u,z,e,g⟩,o⟩
  obtain ⟨p,y,a,t'⟩ := m.flip _ _ z
  refine ⟨p,y,⟨_,a,?_,t'.trans g⟩,o⟩
  change V.act p x.out = ι (A.act p u)
  change x.out = ι u at e
  rw [e,(d u).2]

#print axioms rotated_paid
#print axioms Mobile.transfer

end Flex
end
end SCG.Hardy
