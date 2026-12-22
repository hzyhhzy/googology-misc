import HardyGM.TaggedSum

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

def stretch : Amplifier :=
  (Tame.var.add ((Tame.var.add Tame.var).add (Tame.var.mul Tame.var)).exp).upper

theorem stretch_le (n : ℕ) : n + TreesOf.space n ≤ stretch n :=
  (Tame.var.add ((Tame.var.add Tame.var).add (Tame.var.mul Tame.var)).exp).dominated n

def higher (a b : Amplifier) : Amplifier :=
  ⟨⟨fun n => max (a n) (b n),fun _ _ l => max_le_max (a.mono l) (b.mono l),
    fun n => (a.pos n).trans_le (le_max_left ..)⟩,a.tame.max b.tame⟩

def joined (F G : Fare) : Fare where
  margin := max F.margin G.margin
  steps := G.steps+1+F.steps
  initial := higher F.initial G.initial
  gain := ⟨⟨fun n => F.gain (stretch n)*(G.gain n+5),fun _ _ l =>
      Nat.mul_le_mul (F.gain.mono (stretch.mono l)) (Nat.add_le_add_right (G.gain.mono l) _),
      fun n => Nat.mul_pos (F.gain.pos _) (by omega)⟩,
    (F.gain.tame.comp stretch.tame).mul (G.gain.tame.add (Tame.const 5))⟩

theorem Ready.first (a : Ready (joined F G) P M w c) : Ready F P M w c :=
  ⟨a.seen,(Nat.add_le_add_left (le_max_left ..) _).trans a.room,a.start,
    (le_max_left ..).trans a.seed⟩

theorem Ready.second (a : Ready (joined F G) P M w c) : Ready G P M w c :=
  ⟨a.seen,(Nat.add_le_add_left (le_max_right ..) _).trans a.room,a.start,
    (le_max_right ..).trans a.seed⟩

abbrev Tip (E : I → Expanded ι α β) := Σ i : I, (E i).loc

def buds (D : Family P I) (E : I → Expanded ι α β) : Family P (Tip E) :=
  ⟨fun s a => D.on s a.1,fun e h => D.grow e h⟩

abbrev value (E : I → Expanded ι α β) (a : Tip E) :=
  (E a.1).whole.restrict a.2.val

abbrev inherited (E : I → Expanded ι α β) (f : I → ℕ) (a : Tip E) := f a.1

@[instance_reducible] def tipsOrder (E : I → Expanded ι α β) (cv : V.Compatible (· ≤ ·)) : Preorder (Tip E) where
  le a b := V.flex (value E a) (value E b)
  le_refl a := V.of_sim (Simulated.refl _)
  le_trans := fun _ _ _ => Motion.trans cv

theorem bud_budget
    (h : Budgeted w c (fun i => (E i).whole) D M i W rate n time L z) :
    Budgeted w c (value E) (buds D E) M i W rate n (inherited E time)
      (inherited E L) (inherited E z) := by
  refine ⟨h.paid,?_,fun a => h.pos _,?_⟩
  · intro s a u e m
    exact h.used s a.1 u e ((Mask.member_sub (E a.1) a.2.property).edgeSet_subset m)
  intro s a u
  have b := Mask.member_sub (E a.1) a.2.property
  obtain ⟨l,t,f⟩ := h.size s a.1 u
  exact ⟨l,(Set.ncard_le_ncard b.vertexSet_subset (E a.1).whole.G.vertexSet_finite).trans t,
    (Set.ncard_le_ncard b.edgeSet_subset (E a.1).whole.G.edgeSet_finite).trans f⟩

end Costs

#print axioms Costs.bud_budget
end
end SCG.Hardy
