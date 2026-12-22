import HardyGM.HeartRate

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Family P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


variable {F G : Fare}
  {ι : Ω ↪o Φ} {W : Family P (Stamped Φ)} {rate : Stamped Φ → ℕ}
  {E : I → Expanded ι α β}

variable {orig : Origin P Ω}

theorem Carried.bud
    (a : Carried orig ι (fun x => (E x).whole) D M time L z) :
    Carried orig ι (value E) (buds D E) M (inherited E time) (inherited E L) (inherited E z) := by
  refine ⟨a.funds,a.size.pre Sigma.fst,fun _ _ d => a.price _ _ d,?_⟩
  intro s x d e m
  exact a.label s x.1 d e ((Mask.member_sub (E x.1) x.2.property).edgeSet_subset m)

theorem Carried.main [Preorder (Tip E)] (G : Fare)
    (a : Carried orig ι (fun x => (E x).whole) D M time L z) :
    Carried orig (ι.trans (DisjointUnionQuasiOrder.inlEmb Φ (Tip E)))
      (Costs.main E) D M time (nextCost G z L) (fun x => stretch (z x)) := by
  refine ⟨a.funds,a.size.post stretch.mono (fun n => (Nat.le_add_right ..).trans
    (stretch_le n)),?_,?_⟩
  · intro s x d
    exact (a.price _ _ d).trans (Nat.le_mul_of_pos_left (L x)
      (by omega : 0 < G.gain (z x)+5))
  intro s x d e k y h
  change e ∈ (E x).base.G.edgeSet at k
  rw [(E x).heart.edgeSet_eq] at k
  unfold Costs.main at h
  rcases k with k|⟨A,m,rfl⟩
  · rw [Mask.oldLabel _ _ k] at h
    exact a.label _ _ d _ (Mask.partEdge _ k) _ (Sum.inl.inj h)
  rw [Mask.newLabel _ _ m] at h
  cases h

theorem Carried.marker {R : I → Patchwork Φ α β}
    {R' : I → Patchwork (DisjointUnionQuasiOrder Φ PUnit.{1}) α β}
    (a : Carried orig ι R D M time L z)
    (e : ∀ x, ∀ m ∈ (R' x).G.edgeSet, (R' x).φ m = Sum.inr PUnit.unit ∨
      (m ∈ (R x).G.edgeSet ∧ (R' x).φ m = Sum.inl ((R x).φ m))) :
    Carried orig (ι.trans (DisjointUnionQuasiOrder.inlEmb Φ PUnit.{1})) R' D M time
      (fun x => 9*L x) (fun x => z x+1) := by
  refine ⟨a.funds,a.size.post (g := Nat.succ) (fun _ _ u => Nat.succ_le_succ u)
    (fun _ => Nat.le_succ _),?_,?_⟩
  · exact fun _ _ d => (a.price _ _ d).trans (Nat.le_mul_of_pos_left _ (by decide))
  intro s x d m r y g
  rcases e x m r with u|⟨b,t⟩
  · rw [u] at g
    cases g
  rw [t] at g
  exact a.label s x d m b y (Sum.inl.inj g)

end Costs
#print axioms Costs.Carried.main
#print axioms Costs.Carried.marker
end
end SCG.Hardy
