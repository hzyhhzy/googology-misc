import HardyGM.Detach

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

abbrev TagΩ (Ω : Type) := DisjointUnionQuasiOrder Ω PUnit.{1}

def extra (Z : Family P (Stamped Ω)) : Family P (Stamped (TagΩ Ω)) :=
  ⟨fun s x => (Z.sum (allOf P PUnit.{1})).on s (pairOf x),
   fun h d => (Z.sum (allOf P PUnit.{1})).grow h d⟩

def extraCost (cost : Stamped Ω → ℕ) (x : Stamped (TagΩ Ω)) :=
  sumCost cost (fun _ => 4) x

theorem extra_post (h : Ready F P M w c)
    (p : Posted w c Z (Stamped.rel (· ≤ ·)) M i cost) :
    Posted w c (extra Z) (Stamped.rel (· ≤ ·)) M (i+2) (extraCost cost) := by
  have l : j ≤ w.top := (Nat.le_add_right ..).trans h.room
  have t : Fintype.card PUnit.{1} ≤ c := by
    rw [Fintype.card_punit]
    have := h.start
    omega
  have u := Posted.finite (i := i) h.seen l t (allOf P PUnit.{1}) (· ≤ ·) le_refl
  refine (Posted.sum h.seen l (Posted.up p (Nat.le_succ i)) u).rename pairOf
    (fun _ _ a => a) (fun _ _ _ => le_rfl) ?_
  rintro _ ⟨_,(_|_)⟩ ⟨_,(_|_)⟩ _ _ e
  · cases e with
    | left t => exact Or.imp (fun g => DisjointUnionLE.inl g) id t
  · cases e
  · cases e
  cases e with
  | right t => exact .inl (.inr t)

def detach (F : Fare) : Fare where
  margin := F.margin
  steps := 2+F.steps
  initial := F.initial
  gain := ⟨⟨fun n => F.gain (n+1)*9,fun _ _ l => Nat.mul_le_mul_right _
    (F.gain.mono (Nat.succ_le_succ l)),fun _ => Nat.mul_pos (F.gain.pos _) (by decide)⟩,
    (F.gain.tame.comp (Tame.var.add (Tame.const 1))).mul (Tame.const 9)⟩

theorem marker {H' : I → Patchwork (TagΩ Ω) α β} (h : Ready F P M w c)
    (a : Budgeted w c H D M i Z cost n time L z)
    (b : ∀ x, (H' x).G.vertexSet = (H x).G.vertexSet ∧
      (H' x).G.edgeSet.ncard ≤ (H x).G.edgeSet.ncard + 1)
    (e : ∀ x, ∀ m ∈ (H' x).G.edgeSet, (H' x).φ m = Sum.inr PUnit.unit ∨
      (m ∈ (H x).G.edgeSet ∧ (H' x).φ m = Sum.inl ((H x).φ m))) :
    Budgeted w c H' D M (i+2) (extra Z) (extraCost cost) n time
      (fun x => 9*L x) (fun x => z x+1) := by
  refine ⟨extra_post h a.paid,?_,fun x => Nat.mul_pos (by decide) (a.pos _),?_⟩
  · intro s x d m u
    have l := a.pos x
    rcases e x m u with t|⟨r,t⟩
    · rw [t]
      exact ⟨trivial,by change 4+5 ≤ 9*L x;omega⟩
    rw [t]
    obtain ⟨v,k⟩ := a.used s x d m r
    exact ⟨v,by change cost (time x,(H x).φ m)+5 ≤ 9*L x;omega⟩
  intro s x d
  obtain ⟨l,t,r⟩ := a.size s x d
  unfold Fits
  rw [(b x).1]
  exact ⟨l.trans (Nat.le_succ _),t.trans (Nat.le_succ _),(b x).2.trans (Nat.succ_le_succ r)⟩

end Costs
#print axioms Costs.marker
end
end SCG.Hardy
