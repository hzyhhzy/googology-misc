import HardyGM.OriginalEdges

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
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Roster P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


variable {F G : Fare} {orig : Origin P Ω}
  {ι : Ω ↪o Φ} {W : Family P (Stamped Φ)} {rate : Stamped Φ → ℕ}
  {E : I → Expanded ι α β}

theorem join (b : Price orig U C cond F) (cv : V.Compatible (· ≤ ·))
    (v : U.Extends V ι) (wq : cond → WellQuasiOrderedLE Φ)
    (h : Ready (joined F G) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c (fun i => (E i).whole) D M i W rate
      ((joined F G).initial w.top) time L z)
    (src : Carried orig ι (fun i => (E i).whole) D M time L z)
    (p : Posted w c (buds D E) (Records (V.sim (value E)) (inherited E time))
      M (i+G.steps) (inherited E (priceBy G z L)))
    (base : ∀ s x, D.on s x → (C.part (time x) (z x) (L x)).on s (E x).base)
    (wq' : cond → ∀ g : ℕ → Tip E, ∃ i j, i < j ∧ Simulated (value E (g i)) (value E (g j))) :
    Posted w c D (Records (V.sim (fun x => (E x).whole)) time) M (i+(joined F G).steps)
      (fun x => (joined F G).gain (z x)*L x) := by
  let _ := tipsOrder E cv
  have q : cond → WellQuasiOrderedLE (DisjointUnionQuasiOrder Φ (Tip E)) := by
    intro h
    refine wellQuasiOrderedLE_disjointUnion (wq h) ⟨?_⟩
    intro g
    obtain ⟨i,j,u,e⟩ := wq' h g
    exact ⟨i,j,u,V.of_sim e⟩
  have g := heart_budget h a p
  have y := b (Base.same P) (ι.trans (DisjointUnionQuasiOrder.inlEmb Φ (Tip E)))
    (V.plus (Tip E)) (cv.plus _) (v.trans (V.incl _)) q (main E) D h.first (act.up (by omega)) g (src.main G)
    (fun s x d => ⟨(E x).base,C.more ((Nat.le_add_right ..).trans (stretch_le _))
      (Nat.le_mul_of_pos_left _ (by omega : 0 < G.gain (z x)+5)) (base s x d),Mask.complete _ _⟩)
  rw [show i+(joined F G).steps = i+G.steps+1+F.steps by
    change i + (G.steps+1+F.steps) = _; omega]
  refine y.rename id (fun _ _ d => d) ?_ ?_
  · intro s x _
    exact (Nat.mul_assoc (F.gain (stretch (z x))) (G.gain (z x)+5) (L x)).ge
  intro s x y _ _ e
  exact Or.imp (Mask.reflect _ _ _ _ (fun _ _ h => h)) id e

theorem join_full (b : Price orig U C₁ cond F) (d : Price orig U C₂ cond G)
    (cv : V.Compatible (· ≤ ·)) (v : U.Extends V ι) (wq : cond → WellQuasiOrderedLE Φ)
    (h : Ready (joined F G) P M w c) (act : Active orig.credit w c i)
    (a : Budgeted w c (fun i => (E i).whole) D M i W rate
      ((joined F G).initial w.top) time L z)
    (src : Carried orig ι (fun i => (E i).whole) D M time L z)
    (base : ∀ s x, D.on s x → (C₁.part (time x) (z x) (L x)).on s (E x).base)
    (children : ∀ s x, D.on s x → ∀ A ∈ (E x).loc, (C₂.part (time x) (z x) (L x)).on s ((E x).part.restrict A))
    (pres : ∀ x, ∃ s, D.on s x)
    (t : cond → WellBehaved (support C₂.all)) :
    Posted w c D (Records (V.sim (fun x => (E x).whole)) time) M (i+(joined F G).steps)
      (fun x => (joined F G).gain (z x)*L x) := by
  have q (s) (y : Tip E) (u : (buds D E).on s y) :
      ∃ X, (C₂.part (time y.1) (z y.1) (L y.1)).on s X ∧ IsCompletion ι X (value E y) :=
    ⟨_,children _ _ u _ y.2.property,
      (E y.1).comp.restrict ((E y.1).heart.isRootedLocation.isComplemented y.2.property).le⟩
  refine join b cv v wq h act a src ?_ base ?_
  · exact d (Base.same P) ι V cv v wq _ _ h.second act (shrink (bud_budget a) (le_max_right ..)) src.bud q
  intro n g
  apply t n Φ ι (wq n) (fun i => value E (g i))
  intro i
  obtain ⟨s,l⟩ := pres (g i).1
  obtain ⟨X,r,e⟩ := q s (g i) l
  exact ⟨X,⟨s,C₂.forget r⟩,e⟩

end Costs
#print axioms Costs.join_full
end
end SCG.Hardy
