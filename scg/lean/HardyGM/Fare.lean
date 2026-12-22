import HardyGM.Roster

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


/-- A numerical contract for arbitrary completions of a family of
    partial patchworks. Only the margin affects the ordinal subscript.
    Stage count, initial size and gains affect notation size. -/
structure Fare where
  margin : ℕ
  steps : ℕ
  initial : Amplifier
  gain : Amplifier

structure Ready (F : Fare) (P : Frame j) (M : P.Pt → ℕ) (w : Lane) (c : ℕ) : Prop where
  seen : Shown P M w.start c
  room : j+F.margin ≤ w.top
  start : w.top+3 ≤ c
  seed : F.initial w.top ≤ c

def Price (orig : Origin P Ω) (U : Motion Ω) (C : Roster P (PartialPatchwork Ω α β)) (cond : Prop) (F : Fare) :=
  ∀ {k} {Q : Frame k} (f : Base P Q) {Φ : Type} [Preorder Φ] (ι : Ω ↪o Φ)
    (V : Motion Φ), V.Compatible (· ≤ ·) → U.Extends V ι → (cond → WellQuasiOrderedLE Φ) →
    ∀ {I : Type} (H : I → Patchwork Φ α β) (D : Family Q I)
    {N : Q.Pt → ℕ} {w : Lane} {c i : ℕ} {Z : Family Q (Stamped Φ)}
    {cost : Stamped Φ → ℕ} {time L z : I → ℕ},
    Ready F Q N w c → Active orig.credit w c i → Budgeted w c H D N i Z cost (F.initial w.top) time L z →
    Carried (orig.pull f) ι H D N time L z →
    (∀ s x, D.on s x → ∃ X, (C.part (time x) (z x) (L x)).on (f.atP s) X ∧ IsCompletion ι X (H x)) →
    Posted w c D (Records (V.sim H) time) N (i+F.steps) (fun x => F.gain (z x)*L x)

variable {F G : Fare} {orig : Origin P Ω}

theorem Price.pull (a : Price orig U C cond F) (f : Base P Q) :
    Price (orig.pull f) U (C.pull f) cond F :=
  fun g => a (f.thenBase g)

theorem Price.sub (a : Price orig U C cond F) (p : ∀ t z L s x, (C₁.part t z L).on s x → (C.part t z L).on s x) :
    Price orig U C₁ cond F := by
  intro _ _ f Φ _ ι V cv v hz I H D N w c i Z cost time L z h act b o e
  apply a f ι V cv v hz H D h act b o
  intro s x u
  obtain ⟨X,d,t⟩ := e s x u
  exact ⟨X,p _ _ _ _ _ d,t⟩

theorem shrink (a : Budgeted w c H D M i Z cost n time L z) (l : m ≤ n) :
    Budgeted w c H D M i Z cost m time L z :=
  ⟨a.paid,a.used,a.pos,fun s x u =>
    ⟨l.trans (a.size s x u).1,(a.size s x u).2⟩⟩

theorem Price.total (a : Price orig U C cond F) (u : U.Compatible (· ≤ ·))
    (hz : cond → WellQuasiOrderedLE Ω) (h : Ready F P M w c) (act : Active orig.credit w c i)
    (b : Budgeted w c H D M i Z cost (F.initial w.top) time L z)
    (o : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (m : ∀ s x, D.on s x → (C.part (time x) (z x) (L x)).on s (toPartialPatchwork (H x))) :
    Posted w c D (Records (U.sim H) time) M (i+F.steps) (fun x => F.gain (z x)*L x) :=
  a (Base.same P) ((OrderIso.refl Ω).toOrderEmbedding) U u (Motion.Extends.id U)
    hz H D h act b o (fun _ _ d => ⟨_,m _ _ d,identity_completion _⟩)

def narrowFee (m : ℕ) : Fare where
  margin := m+5
  steps := overheadAt m
  initial := Amplifier.const (WidthCost.extra (m+1)+m+8) (by omega)
  gain := wholeBill_tame.upper

theorem width [Infinite β] (U : Motion Ω) (orig : Origin P Ω) (m : ℕ) (cond : Prop) :
    Price orig U (Roster.fixed (narrow (α := α) (β := β) P m)) cond (narrowFee m) := by
  intro _ _ f Φ _ ι V cv v hz I H D N w c i Z cost time L z h _ b _ e
  have l : WidthCost.extra (m+1)+m+8 ≤ c := h.seed
  have a : m+8 ≤ (narrowFee m).initial w.top := by
    change m+8 ≤ WidthCost.extra (m+1)+m+8
    omega
  have g : Posted w c D (Records (Grove.sim H) time) N (i+overheadAt m)
      (fun x => wholeBill_tame.upper (z x)*L x) := by
    apply width_post h.seen (by rw [Nat.add_assoc];exact h.room)
      h.start (shrink b a) (by omega)
    · intro s x d e' he
      obtain ⟨X,⟨r,_⟩,t⟩ := e s x d
      rw [t.G_eq] at he
      rw [t.Δ_eq he]
      exact r e' he
    intro s x d
    obtain ⟨X,⟨_,r⟩,t⟩ := e s x d
    rw [t.G_eq]
    exact treeWidthLE_of_hasPatchworkTreeWidthLE r
  exact g.rename id (fun _ _ e => e) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ e => Or.imp (fun a => V.of_sim a) id e)

end Costs
#print axioms Costs.Price.total
#print axioms Costs.width
end
end SCG.Hardy
