import HardyGM.RootFee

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

theorem Posted.alternative {w : Lane} {U V : Family P A} {g : A → ℕ}
    (v : Shown P M w.start c) (l : j ≤ w.top)
    (a : Posted w c U R M i f) (b : Posted w c V R M i g)
    (p : ∀ s x, D.on s x → U.on s x ∨ V.on s x)
    (u : ∀ x, f x+5 ≤ h x) (t : ∀ x, g x+5 ≤ h x) :
    Posted w c D R M (i+1) h := by
  refine (Posted.sum v l a b).represent (fun x y => x = Sum.elim id id y) ?_ ?_
  · intro s x z
    rcases p s x z with r|r
    · exact ⟨.inl x,r,rfl,u x⟩
    exact ⟨.inr x,r,rfl,t x⟩
  rintro _ _ _ _ rfl rfl e
  cases e with
  | left e => exact e
  | right e => exact e


open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Roster P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


variable {F G : Fare} {orig : Origin P Ω}
  {ι : Ω ↪o Φ} {W : Family P (Stamped Φ)} {rate : Stamped Φ → ℕ}
  {E : I → Expanded ι α β}

def addFive (F : Amplifier) : Amplifier :=
  ⟨⟨fun n => F n+5,fun _ _ e => Nat.add_le_add_right (F.mono e) _,fun _ => by omega⟩,
    F.tame.add (Tame.const 5)⟩

def choice (F G : Fare) : Fare where
  margin := max F.margin G.margin
  steps := max F.steps G.steps+1
  initial := higher F.initial G.initial
  gain := addFive (higher F.gain G.gain)

theorem Ready.as_join (h : Ready (choice F G) P M w c) : Ready (joined F G) P M w c :=
  ⟨h.seen,h.room,h.start,h.seed⟩

theorem left_ready (h : Ready (choice F G) P M w c) : Ready F P M w c := h.as_join.first
theorem right_ready (h : Ready (choice F G) P M w c) : Ready G P M w c := h.as_join.second

theorem alternatives {Y Y' : Family P I} {R : I → I → Prop} (h : Ready (choice F G) P M w c)
    (a : Posted w c Y R M (i+F.steps) (priceBy F z L))
    (b : Posted w c Y' R M (i+G.steps) (priceBy G z L))
    (p : ∀ s x, D.on s x → Y.on s x ∨ Y'.on s x)
    (ll : ∀ x, 0 < L x) :
    Posted w c D R M (i+(choice F G).steps) (priceBy (choice F G) z L) := by
  have l : j ≤ w.top := (Nat.le_add_right ..).trans h.room
  rw [show i+(choice F G).steps = i+max F.steps G.steps+1 from
    (Nat.add_assoc i _ _).symm]
  refine Posted.alternative h.seen l
    (Posted.up a (Nat.add_le_add_left (le_max_left ..) _))
    (Posted.up b (Nat.add_le_add_left (le_max_right ..) _)) p ?_ ?_
  · intro x
    change F.gain (z x)*L x+5 ≤ (max (F.gain (z x)) (G.gain (z x))+5)*L x
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.le_mul_of_pos_right _ (ll _))
  intro x
  change G.gain (z x)*L x+5 ≤ (max (F.gain (z x)) (G.gain (z x))+5)*L x
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right ..)) (Nat.le_mul_of_pos_right _ (ll _))

def belongs (D : Family P I) (H : I → Patchwork Φ α β) (C : Roster P (PartialPatchwork Ω α β))
    (ι : Ω ↪o Φ) (time z L : I → ℕ) : Family P I where
  on s x := D.on s x ∧ ∃ X, (C.part (time x) (z x) (L x)).on s X ∧ IsCompletion ι X (H x)
  grow := by
    rintro _ _ _ e ⟨d,X,m,k⟩
    exact ⟨D.grow e d,X,(C.part _ _ _).grow e m,k⟩

theorem Price.union (a : Price orig U C₁ cond F) (b : Price orig U C₂ cond G) :
    Price orig U (C₁.plus C₂) cond (choice F G) := by
  intro _ Q f Φ _ ι V cv v hz I H D N w c i W rate time L z h act d src e
  let Y := belongs D H (C₁.pull f) ι time z L
  let Y' := belongs D H (C₂.pull f) ι time z L
  have z₁ : Budgeted w c H Y N i W rate (F.initial w.top) time L z :=
    ⟨d.paid,fun s x t => d.used s x t.1,d.pos,fun s x t => (shrink d (le_max_left ..)).size s x t.1⟩
  have z₂ : Budgeted w c H Y' N i W rate (G.initial w.top) time L z :=
    ⟨d.paid,fun s x t => d.used s x t.1,d.pos,fun s x t => (shrink d (le_max_right ..)).size s x t.1⟩
  refine alternatives h (a f ι V cv v hz H Y (left_ready h) act z₁ (src.sub (fun _ _ u => u.1)) (fun _ _ t => t.2))
    (b f ι V cv v hz H Y' (right_ready h) act z₂ (src.sub (fun _ _ u => u.1)) (fun _ _ t => t.2)) ?_ d.pos
  intro s x u
  obtain ⟨X,r,o⟩ := e s x u
  exact Or.imp (fun m => ⟨u,X,m,o⟩) (fun m => ⟨u,X,m,o⟩) r

def eitherRoot (F : Fare) := choice F (detach F)

theorem Price.allRoots (a : Price orig U C cond F) :
    Price orig U C.allRoots cond (eitherRoot F) :=
  a.union a.rooted

end Costs
#print axioms Costs.Price.allRoots
end
end SCG.Hardy
