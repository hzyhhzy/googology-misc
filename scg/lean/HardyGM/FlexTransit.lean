import HardyGM.FlexRegistry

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

def roundtrip (V : Motion Φ) (R : Patchwork Φ α β) (v : ℕ)
    (T : Patchwork (Tagged Φ) α β) :=
  ∃ S, T = atFee S v ∧ V.flex R S ∧ V.flex S R

theorem roundtrip_back {R S : Patchwork Φ α β} {T X : Patchwork (Tagged Φ) α β}
    {J : Set β} (b : V.Compatible (· ≤ ·))
    (u : roundtrip V R m T) (v : roundtrip V S n X)
    (h : matchOn (move V) J T X) : V.flex R S := by
  obtain ⟨_,rfl,y,_⟩ := u
  obtain ⟨_,rfl,_,z⟩ := v
  exact Motion.trans b y (Motion.trans b (untag h) z)

variable {Z : Family P (Stamped Φ)} {price : Stamped Φ → ℕ} {ι : Ω ↪o Φ}

theorem Mobile.enter [Nonempty β] {𝓑 : Set (Form α β)}
    (y : Mobile A U h M) (b : V.Compatible (· ≤ ·)) (d : A.Extends V ι)
    {R : Patchwork Φ α β} {t v : ℕ} (n : 0 < v) (z : ℕ)
    (q : ∀ e ∈ R.G.edgeSet, (permit Z price t v).on s (R.φ e))
    (c : ∃ X, (tracked (permit U h t v) 𝓑).on s X ∧ IsCompletion ι X R) :
    ∃ X J, Marked.Fits 𝓑 0 X J ∧
      (Flex.transfer V ι Z price U h).good s t (weight z*v) X J ∧ roundtrip V R v X := by
  obtain ⟨X,⟨W,m,f,r,c,g⟩,l⟩ := c
  have p := c.finish l
  have u : ∀ e ∈ W.marks, ∃ a, (permit U h t v).on s a ∧ R.φ (f e) = ι a := by
    intro e j
    obtain ⟨x,h,v⟩ := g e j
    exact ⟨x,h,l.φ_eq (c.mem (W.subset j)) v⟩
  have live : ∀ e ∈ W.marks, V.active (R.φ (f e)) := by
    intro e j
    obtain ⟨a,w,l⟩ := u e j
    rw [l]
    exact (d _).1.mpr (y.active _ _ w.1)
  let B := corrected V W R f r
  refine ⟨atFee B v,W.marks,⟨W,m,isCompletionOf_relabel _ _,Leaves.refl _⟩,
    ⟨?_,?_⟩,B,rfl,p.flex b live⟩
  · intro e j
    obtain ⟨g,w⟩ := q _ (p.mem j)
    refine ⟨⟨_,(r e).symm,g,rfl,w⟩,?_⟩
    change max 4 v + 8 ≤ weight z*v
    have := weight_pad n z
    omega
  intro e j
  obtain ⟨a,⟨g,w⟩,l⟩ := u e j
  refine ⟨r e,⟨a,g,?_,w⟩,(Nat.le_add_right ..).trans (weight_pad n z)⟩
  change V.act (r e) (V.act (r e).symm (R.φ (f e))) = ι a
  rw [V.comp,Equiv.self_trans_symm]
  exact (V.one _).trans l

#print axioms Mobile.enter

theorem Test.toPrice [Nonempty β] {orig : Origin P Ω}
    (a : Test 𝓕 k 0 F) (v : Monotone 𝓕)
    (r : apex ≤ orig.credit.rank) (m : Mobile A U h orig.funds) :
    Price orig A (roster 𝓕 v U h) True (rosterFee k F) := by
  intro j Q f Φ o ι V b e w I H D N W c i Z cost time L z g l u d C
  have : WellQuasiOrderedLE Φ := w trivial
  have y := m.pull f (N := N) d.funds
  obtain ⟨q,t,p⟩ := ready_roster g
  have r' := y.transfer g.seen ((Nat.le_add_right ..).trans g.room) p (r.trans l.low) b e u.paid
  have z' := roster_clock u d.size
  have g := a.bridge (R := V.sim H) t q r' z'
    (fun x R _ => roundtrip V (H x) (L x) R)
    (fun s x h => y.enter b e (u.pos x) (z x) (u.used s x h) (C s x h))
    (fun _ _ _ _ _ _ m n => roundtrip_back b m n)
  exact Posted.grow g (Nat.add_assoc i 2 F.steps).le
    (fun _ => (Nat.mul_assoc ..).ge)

#print axioms Test.toPrice

end Flex
end
end SCG.Hardy
