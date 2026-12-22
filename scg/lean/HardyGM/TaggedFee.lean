import HardyGM.Annotation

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {A : I → Patchwork Φ S (Set S)} {V : Motion Φ}
  {ι : ColourScheme.Colour hd ↪o Φ}
  {O' : Origin P (ColourScheme.Colour hd)}


variable {u₀ : Credit} {M' : P.Pt → ℕ}

theorem assemble (p : Places rot T M' u₀ F) [WellQuasiOrderedLE Φ]
    (r : (rot.patch hd).Extends V ι)
    (h : Ready (localFee F θ) P M w c) (act : Active u₀ w c i) (m : ∀ s, M' s ≤ M s)
    (a : Budgeted w c A D M i Z cost ((localFee F θ).initial w.top) time L z)
    (v : OrderedSize time z)
    (e : ∀ s x, D.on s x → ∃ X,
      ((heartClass hd T θ).part (time x) (z x) (L x)).on s X ∧ IsCompletion ι X (A x)) :
    Posted w c D (Records (V.sim A) time) M (i+(localFee F θ).steps)
      (fun x => (localFee F θ).gain (z x)*L x) := by
  have q : Ready F P M w c :=
    ⟨h.seen,h.room,h.start,(Nat.le_add_right _ (patterns θ)).trans h.seed⟩
  have u := p (Base.same P) _ (isWQO_taggedOrder Φ θ) _ _ q (act.up (by omega)) m
    (tag_budget (ι := ι) (T := T) h a v)
  rw [show i+(localFee F θ).steps = i+2+F.steps from (Nat.add_assoc _ _ _).symm]
  refine u.represent (fun x y => y.1 = x ∧ Tags ι (A x) y.2) ?_ ?_
  · intro s x d
    obtain ⟨y,b⟩ := annotate a e s x d
    exact ⟨(x,y),b,⟨rfl,b.2.1⟩,(Nat.mul_assoc (F.gain (z x)) 13 (L x)).ge⟩
  rintro _ _ ⟨x,v⟩ ⟨y,w⟩ ⟨rfl,d⟩ ⟨rfl,g⟩ m
  exact Or.imp (Pivot.of_tags r d g) id m

end PaintCost
#print axioms PaintCost.assemble
end
end SCG.Hardy
