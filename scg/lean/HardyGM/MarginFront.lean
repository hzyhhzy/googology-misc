import HardyGM.MarginDepth
import HardyGM.MarginJoint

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.Surface GraphMinor.GM20
open SCG.GMT TreesOf Costs Set LargeCore Rates Flex
namespace Initial
variable {F : Fare} {p θ m k : ℕ} {T : Set GradedSurface}
  {G : ℕ → Fare} {J K W B H : ℕ → ℕ}

/-- A finite bound measured in the two parameters of the structural theorem. -/
def Based (q : ℕ) (f : ℕ → ℕ) :=
  ∃ u, Limit q u ∧ ∀ p n, shellThreshold p ≤ n → shellSurface p ≤ n → f p ≤ u n

namespace Based

theorem threshold (q : ℕ) : Based q shellThreshold := ⟨_,Limit.var,fun _ _ h _ => h⟩
theorem surface (q : ℕ) : Based q shellSurface := ⟨_,Limit.var,fun _ _ _ h => h⟩
theorem const (d : ℕ) : Based q (fun _ => d) := ⟨_,Limit.const d,fun _ _ _ _ => le_rfl⟩

theorem add (a : Based q J) (b : Based q K) : Based q (fun p => J p + K p) := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨f,g,h⟩ := b
  exact ⟨_,v.add g,fun _ _ i j => Nat.add_le_add (w _ _ i j) (h _ _ i j)⟩

theorem mul (a : Based q J) (b : Based q K) : Based q (fun p => J p * K p) := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨f,g,h⟩ := b
  exact ⟨_,v.mul g,fun _ _ i j => Nat.mul_le_mul (w _ _ i j) (h _ _ i j)⟩

theorem option (a : Based q J) (b : Based q K) : Based q (fun p => max (J p) (K p)) := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨f,g,h⟩ := b
  exact ⟨_,v.add g,fun _ _ i j => max_le ((w _ _ i j).trans (Nat.le_add_right ..))
    ((h _ _ i j).trans (Nat.le_add_left ..))⟩

theorem comp (a : Limit q J) (b : Based q K) : Based q (fun p => J (K p)) := by
  obtain ⟨c,u⟩ := a
  obtain ⟨f,v,w⟩ := b
  exact ⟨_,(Limit.iter c).comp (v.add (Limit.const c)),fun _ _ i j =>
    u _ (Nat.le_add_left c _) _ ((w _ _ i j).trans (Nat.le_add_right ..))⟩

theorem square (a : Based q J) : Based q (fun p => (J p)^2) := by
  simp only [Nat.pow_two]
  exact a.mul a

theorem glass (q : ℕ) : Based q window := by
  have a := (threshold q).square
  have e : Based q (fun p => exceptions (shellThreshold p)) :=
    ((((const 2).mul a).add (const 1)).add a).add a
  exact (surface q).option (((((const 2).mul (threshold q)).add (const 3)).add e).add (const 1))

theorem cap (a : Based q J) (d : ℕ) : Based q (fun p => Allowance.cap 3 reserveTags (J p) d) := by
  induction d with
  | zero => exact a
  | succ d ih => exact (ih.add (const 3)).add (const 6)

theorem free (a : Based q J) : Based q (freeLayer J) :=
  (a.cap fixedStages).add (const 14)

theorem bounded (a : Based q J) :
    ∃ c, ∀ n, c ≤ n → ∀ p, shellThreshold p ≤ n → shellSurface p ≤ n →
      J p ≤ repeatFrom (pulse (q+2)) c n := by
  obtain ⟨u,⟨c,r⟩,h⟩ := a
  exact ⟨c,fun n e p i j => (h p n i j).trans (r n e n le_rfl)⟩

end Based

theorem sharp_rate (h : PaintCost.SmallPage q false 2) :
    ∃ G, Costs.Uniform G ∧ (∀ m, Sharp m (G m)) ∧ Limit q (fun m => (G m).margin) := by
  obtain ⟨G,u,g,v⟩ := h
  have t := (Tame.const 6).mul Tame.var
  exact ⟨_,BareRate.thin_uniform (u.compose t) t,BareRate.sharp_at g,
    (v.comp ((Limit.const 6).mul Limit.var)).add (Limit.const 6)⟩

end Initial
#print axioms Initial.sharp_rate

end
end SCG.Hardy
