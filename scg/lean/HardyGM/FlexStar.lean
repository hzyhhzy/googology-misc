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

theorem park_raw {Y U : Family P Ω} {R : Patchwork Ω α β} {J : Set β}
    {𝓕 : Set (Form α β)} {N : ℕ} (d : ∀ s x, U.on s x → A.active x) (u : Marked.Valid A Y U s R J)
    (j : Marked.Fits (Marked.star 𝓕) N R J) (a : ∀ W ∈ 𝓕, IsActive W.base) :
    ∃ X L, Marked.Fits 𝓕 N X L ∧ Marked.Valid (Marked.above A) Y.bottom U.bottom s X L ∧ Park A R J X L := by
  obtain ⟨W,⟨B,h,g,k,r,v,y⟩,o,c⟩ := j
  have eq : W.marks = B.marks ∩ R.G.edgeSet := by rw [o.G_eq,v]
  rw [eq] at c
  let L := J ∪ (B.marks \ R.G.edgeSet)
  let X := B.base.relabel (pad R)
  refine ⟨X,L,⟨B,h,isCompletionOf_relabel _ _,?_,?_⟩,⟨?_,?_⟩,⟨?_,fun _ => rfl,?_,
    same_rem o.sameBase y⟩⟩
  · exact union_subset (c.sub.trans inter_subset_left) sdiff_subset
  · refine (ncard_le_ncard ?_ ((B.finite.inter_of_left _).sdiff)).trans c.few
    intro e n
    have m : e ∈ R.G.edgeSet := not_not.mp fun f => n.2 (Or.inr ⟨n.1,f⟩)
    exact ⟨⟨n.1,m⟩,fun t => n.2 (Or.inl t)⟩
  · intro e _ x z
    change (x : WithBot Ω) = pad R e at z
    unfold pad at z
    split at z
    · rename_i m
      exact (WithBot.coe_inj.mp z).symm ▸ u.1 _ m
    exact False.elim (WithBot.coe_ne_bot z)
  · rintro e (m|m)
    · obtain ⟨p,t⟩ := u.2 e m
      refine ⟨p,fun x z => ?_⟩
      change (x : WithBot Ω) = (Marked.above A).act p (pad R e) at z
      rw [pad,ite_eq_left (c.sub m).2] at z
      have i : x = A.act p (R.φ e) := WithBot.coe_inj.mp z
      exact i.symm ▸ t
    refine ⟨1,fun x z => ?_⟩
    rw [Motion.one] at z
    change (x : WithBot Ω) = pad R e at z
    rw [pad,ite_eq_right m.2] at z
    exact False.elim (WithBot.coe_ne_bot z)
  · have l : IsCompletionOf (B.base.restrict W.base.G) (X.restrict W.base.G) :=
      ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    refine ⟨?_,?_,?_,a _ h⟩
    · rw [o.G_eq]
      exact g
    · rw [o.G_eq]
      exact k
    rw [o.G_eq]
    exact l.symm.trans (r.trans o)
  intro e he m
  have i := m.resolve_right (fun g => g.2 he)
  obtain ⟨p,t⟩ := u.2 _ i
  exact ⟨i,(A.stays _ _).mp (d _ _ t)⟩

theorem pad_more {t r : ℕ} {x : WithBot Ω}
    (y : (T.full t r).bottom.on s x) :
    (T.padded.full t (r+9)).on s x := by
  have h := pad_in.mpr y
  exact ⟨h.1,Nat.add_le_add_right h.2 _⟩

theorem pad_good {t r : ℕ} {X : Patchwork (WithBot Ω) α β} {J : Set β}
    (y : Marked.Valid (Marked.above A) (T.full t r).bottom (T.live t r).bottom s X J) :
    T.padded.good s t (r+9) X J := by
  refine ⟨fun e m => pad_more (T := T) (y.1 _ m),?_⟩
  intro e m
  obtain ⟨p,v⟩ := y.2 e m
  have h := pad_in.mpr v
  exact ⟨p,h.1,h.2.trans (Nat.le_add_right ..)⟩

theorem Test.star (h : Test 𝓕 k n F) (v : ∀ z, ∀ W ∈ 𝓕 z, IsActive W.base) :
    Test (fun z => Marked.star (𝓕 z)) k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  have : WellQuasiOrderedLE (WithBot Ω) := bottom_wqo
  have dim := (Nat.le_succ _).trans (enough v₀)
  have e := a.padded v₀.seen dim (by have := v₀.start;omega)
  have clock : Clocked k F W₀ D time (fun x => L₀ x+9) z₀ :=
    ⟨d₀.size,fun _ => by omega,d₀.start,d₀.large⟩
  have t := h.bridge (R := matching A G M) h₀ (reserved (earlier v₀)) e clock
    (fun i => Park A (G i) (M i)) (by
      intro s i y
      obtain ⟨X,J,r,b,g⟩ := park_raw (a.active _ _) (u s i y) (c s i y) (v _)
      exact ⟨X,J,r,pad_good b,g⟩)
    (fun _ _ _ _ _ _ b k => b.back k)
  refine Posted.grow (unpost dim t) (by simp only [Flex.bump];omega) ?_
  intro i
  change F.gain (z₀ i)*(L₀ i+9)+1 ≤ F.gain (z₀ i)*weight (z₀ i)*L₀ i
  rw [Nat.mul_assoc]
  have p := weight_pad (d₀.pos i) (z₀ i)
  exact (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (F.gain.pos _)))

#print axioms Test.star

end Flex
end
end SCG.Hardy
