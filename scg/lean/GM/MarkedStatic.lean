import GM.MarkedCopy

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

/-- The family of partial hearts. Only original marked edges are required to
have labels in the small alphabet. The remaining positions can be completed. -/
def tracked (U : Family P Ω) (𝓕 : Set (Form α β)) :
    Family P (PartialPatchwork Ω α β) where
  on s R := ∃ W ∈ 𝓕, ∃ f t, Copy W R f t ∧
    ∀ e ∈ W.marks, ∃ x, U.on s x ∧ R.φ (f e) = (x : WithBot Ω)
  grow := by
    rintro s t R m ⟨W,l,f,p,c,b⟩
    refine ⟨W,l,f,p,c,?_⟩
    intro e y
    obtain ⟨x,h,v⟩ := b _ y
    exact ⟨x,U.grow m h,v⟩

def silent (Ω : Type) : Motion Ω :=
  ⟨fun _ => True,fun _ x => x,fun _ => rfl,fun _ _ _ => rfl,
    fun _ _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem silent_ok : (silent Ω).Compatible (· ≤ ·) :=
  fun _ _ a => ⟨Iff.rfl,fun _ => a⟩

def serial (W : Form α β) (R : Patchwork Ω α β) (f : β → β) (t : β → Spin) :
    Patchwork (GM20.Discrete Spin × Ω) α β :=
  W.base.relabel (fun e => (t e,R.φ (f e)))

variable {f f' : β → β} {t' : β → Spin} {W' : Form α β}

theorem Copy.silent_both [Nonempty β] (c : Copy W R f t) :
    let X := (silent Ω).roll t (W.base.relabel (R.φ ∘ f))
    Simulated X R ∧ Simulated R X := by
  apply c.both rfl rfl _ (fun _ _ => rfl) (fun _ _ => rfl)
  intro e _
  exact ite_eq_left trivial

theorem Copy.plain [Nonempty β] (c : Copy W R f t) (d : Copy W' T f' t')
    (b : Simulated (serial W R f t) (serial W' T f' t')) : Simulated R T := by
  obtain ⟨v,g,z⟩ := b
  let X := W.base.relabel (R.φ ∘ f)
  let Y := W'.base.relabel (T.φ ∘ f')
  have k : IsRealizableExpansion X Y v g :=
    realizable_transfer z ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      (fun e m => (z.1.φ_le e m).2) z.1.roots_length z.1.roots_mem
  have p : IsRealizableExpansion ((silent Ω).roll (t' ∘ g) X) ((silent Ω).roll t' Y) v g :=
    ⟨Motion.transport silent_ok k.1 t',k.2⟩
  have eq : SameBase ((silent Ω).roll (t' ∘ g) X) ((silent Ω).roll t X) := by
    refine ⟨rfl,rfl,?_,fun _ _ => rfl⟩
    intro e m
    have u : t e = t' (g e) := (z.1.φ_le e (X.dom_subset m)).1
    rw [Motion.μ,Motion.μ,Function.comp_apply,u]
  refine c.silent_both.2.trans (Simulated.trans ?_ d.silent_both.1)
  exact ⟨v,g,realizable_transfer p eq ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    k.1.φ_le k.1.roots_length k.1.roots_mem⟩

theorem Rated.tracked_static [Nonempty β] (h : Rated 𝓕) :
    GM18.WellBehaved (support (tracked U 𝓕)) := by
  intro Φ _ ι w G m
  have : WellQuasiOrderedLE (GM20.Discrete Spin) := wqo_discrete _
  have o : ∀ i, ∃ W ∈ 𝓕, ∃ f t, Copy W (G i) f t := by
    intro i
    obtain ⟨X,⟨_,W,k,f,t,c,_⟩,z⟩ := m i
    exact ⟨W,k,f,t,c.finish z⟩
  choose B a f t c using o
  obtain ⟨i,k,l,y⟩ := h.static (GM20.Discrete Spin × Φ) inferInstance
    (fun i => serial (B i) (G i) (f i) (t i))
    (fun i => ⟨_,mem_image_of_mem _ (a i),isCompletionOf_relabel _ _⟩)
  exact ⟨i,k,l,(c i).plain (c k) y⟩

#print axioms Rated.tracked_static

end Marked

end Halls

end
end SCG.GMT
