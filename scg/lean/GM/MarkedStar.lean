import GM.PartialStar
import GM.MarkedBottom

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

def star (𝓕 : Set (Form α β)) : Set (Form α β) :=
  {W | ∃ U ∈ 𝓕, IsComplemented U.base.G W.base.G ∧ W.base.G.roots = U.base.G.roots ∧
    IsCompletionOf (U.base.restrict W.base.G) W.base ∧ W.marks = U.marks ∩ W.base.G.edgeSet ∧
    W.base.IsRemovable}

def pad (R : Patchwork Ω α β) (e : β) : WithBot Ω :=
  if e ∈ R.G.edgeSet then ↑(R.φ e) else ⊥

structure Park (A : Motion Ω) (R : Patchwork Ω α β) (J : Set β)
    (S : Patchwork (WithBot Ω) α β) (L : Set β) : Prop where
  data : StarStep R S
  fill : ∀ e, S.φ e = pad R e
  kept : ∀ e ∈ R.G.edgeSet, e ∈ L → e ∈ J ∧ A.active (R.φ e)
  rem : R.IsRemovable

variable {Q Q' : Patchwork (WithBot Ω) α β}

def keptTurn (R : Patchwork Ω α β) (t : β → Spin) (e : β) :=
  if e ∈ R.G.edgeSet then t e else 1

omit [Preorder Ω] in
theorem Park.turned (p : Park A R J Q L) (z : FixedOff L t) :
    StarStep (A.roll (keptTurn R t) R) ((above A).roll t Q) := by
  refine ⟨p.data.compl,p.data.roots_eq,⟨p.data.restr.G_eq,p.data.restr.dom_eq,?_,
    p.data.restr.Δ_eq⟩,p.data.active⟩
  intro e m
  have m' : e ∈ R.dom := p.data.restr.dom_eq ▸ m
  have k := R.dom_subset m'
  change A.word (keptTurn R t e) (R.φ e) (R.μ e) =
    (above A).word (t e) (Q.φ e) ((Q.restrict R.G).μ e)
  rw [p.data.restr.μ_eq m,keptTurn,ite_eq_left k]
  by_cases a : e ∈ L
  · rw [Motion.word,ite_eq_left (p.kept _ k a).2,Motion.word,ite_eq_left (show (above A).active (Q.φ e) from trivial)]
  rw [z _ a,Motion.word_one,Motion.word_one]

theorem Park.back (p : Park A R J Q L) (p' : Park A T J' Q' L')
    (u : matchOn (above A) L Q Q') : matchOn A J R T := by
  obtain ⟨t,z,v,g,b⟩ := u
  refine ⟨keptTurn R t,?_,?_⟩
  · intro e m
    unfold keptTurn
    split
    · rename_i k
      exact z e (fun x => m (p.kept _ k x).1)
    rfl
  have r : ∀ e ∈ R.G.edgeSet, g e ∈ T.G.edgeSet ∧
      (A.roll (keptTurn R t) R).φ e ≤ T.φ (g e) := by
    intro e k
    have d := b.1.φ_le _ (p.data.compl.le.edgeSet_subset k)
    rw [Motion.φ,p.fill,p'.fill,pad,pad,ite_eq_left k] at d
    change WithBot.some (A.act (t e) (R.φ e)) ≤ _ at d
    by_cases m : g e ∈ T.G.edgeSet
    · rw [ite_eq_left m] at d
      rw [Motion.φ,keptTurn,ite_eq_left k]
      exact ⟨m,WithBot.coe_le_coe.mp d⟩
    rw [ite_eq_right m] at d
    exact (WithBot.not_coe_le_bot _ d).elim
  exact dropStar (p.turned z) p'.data b p'.rem (fun e k => (r e k).1) (fun e k => (r e k).2)

#print axioms Park.back

end Marked

end Halls

end
end SCG.GMT
