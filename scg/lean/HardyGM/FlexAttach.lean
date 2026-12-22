import HardyGM.FlexTest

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

variable {Z : Family P (Stamped Φ)} {price : Stamped Φ → ℕ}

def bothTimes (x : Stamped (Pair Ω Φ)) : Stamped Ω ⊕ Stamped Φ :=
  Sum.map (Prod.mk x.1) (Prod.mk x.1) x.2

def bothLabels (Y : Family P (Stamped Ω)) (Z : Family P (Stamped Φ)) :
    Family P (Stamped (Pair Ω Φ)) where
  on s x := (Y.sum Z).on s (bothTimes x)
  grow e u := (Y.sum Z).grow e u

def leftLabels (U : Family P (Stamped Ω)) (Φ : Type) : Family P (Stamped (Pair Ω Φ)) where
  on s x := ∃ z, U.on s (x.1,z) ∧ x.2 = .inl z
  grow e u := by
    obtain ⟨z,a,b⟩ := u
    exact ⟨z,U.grow e a,b⟩

def leftCost (h : Stamped Ω → ℕ) (x : Stamped (Pair Ω Φ)) : ℕ :=
  Sum.elim (fun z => h (x.1,z)) (fun _ => 0) x.2

def Stock.attach (T : Stock P A) (Z : Family P (Stamped Φ)) (price : Stamped Φ → ℕ) :
    Stock P (A.plus Φ) where
  main := bothLabels T.main Z
  hot := leftLabels T.hot Φ
  price x := sumPrice T.price price (bothTimes x)
  toll := leftCost T.toll

theorem metered_map {R : I → I → Prop} {S : J → J → Prop}
    {E : Family P J} {f : I → ℕ} {g : J → ℕ}
    (u : Metered E S M d g a) (r : I → J → Prop)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ r x b ∧ g b ≤ f x)
    (back : ∀ x y b e, r x b → r y e → S b e → R x y) : Metered D R M d f a :=
  u.encode ⟨fun _ => r,fun _ t => t,fun t => by
    obtain ⟨b,a,p,_⟩ := get _ _ t
    exact ⟨b,a,p⟩,fun x y => back _ _ _ _ x y⟩ get

theorem left_meter (b : Metered U (Stamped.rel (· ≤ ·)) M d h a) :
    Metered (leftLabels U Φ) (Stamped.rel (· ≤ ·)) M d (leftCost h) a := by
  refine metered_map b (fun x y => x = (y.1,Sum.inl y.2)) ?_ ?_
  · rintro s ⟨t,x⟩ ⟨z,e,u⟩
    change x = .inl z at u
    subst x
    exact ⟨_,e,rfl,le_rfl⟩
  rintro _ _ _ _ rfl rfl u
  exact Or.imp (fun q => DisjointUnionLE.inl q) id u

theorem both_paid (v : Shown P M w.start c) (l : j ≤ w.top)
    (y : Posted w c Y (Stamped.rel (· ≤ ·)) M i value)
    (u : Posted w c Z (Stamped.rel (· ≤ ·)) M i price) :
    Posted w c (bothLabels Y Z) (Stamped.rel (· ≤ ·)) M (i+1)
      (fun x => sumPrice value price (bothTimes x)) := by
  refine (Posted.sum v l y u).rename bothTimes (fun _ _ e => e)
    (fun _ _ _ => le_rfl) ?_
  rintro s ⟨t,(_|x)⟩ ⟨t',(_|y)⟩ _ _ e
  · cases e with | left b => exact Or.imp (fun q => DisjointUnionLE.inl q) id b
  · cases e
  · cases e
  cases e with | right b => exact Or.imp (fun q => DisjointUnionLE.inr q) id b

theorem live_left {t v : ℕ} {x : Pair Ω Φ} :
    ((T.attach Z price).live t v).on s x ↔ ∃ z, (T.live t v).on s z ∧ x = .inl z := by
  constructor
  · rintro ⟨⟨z,e,rfl⟩,b⟩
    exact ⟨z,⟨e,b⟩,rfl⟩
  rintro ⟨z,⟨t,b⟩,rfl⟩
  exact ⟨⟨z,t,rfl⟩,b⟩

theorem Funds.attach (u : Funds T w c M i) (v : Shown P M w.start c) (l : j ≤ w.top)
    (b : Posted w c Z (Stamped.rel (· ≤ ·)) M i price) :
    Funds (T.attach Z price) w c M (i+1) := by
  obtain ⟨a,p,r⟩ := u.meter
  refine ⟨u.stage.trans (w.monotone (Nat.le_succ _)),u.compat.plus _,
    both_paid v l u.paid b,⟨a,p,left_meter r⟩,?_,?_⟩
  · intro t v s x e
    obtain ⟨z,k,rfl⟩ := live_left.mp e
    exact u.active t v s z k
  intro t v s x e
  obtain ⟨z,k,rfl⟩ := live_left.mp e
  obtain ⟨p,q,r⟩ := u.flip _ _ _ _ k
  exact ⟨p,q,live_left.mpr ⟨_,r,rfl⟩⟩

#print axioms Funds.attach

end Flex
end
end SCG.Hardy
