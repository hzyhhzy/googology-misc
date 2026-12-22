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

abbrev Pair (Ω Φ : Type) := DisjointUnionQuasiOrder Ω Φ

def line (U : Family P Ω) (Φ : Type) : Family P (Pair Ω Φ) :=
  U.send Sum.inl (fun _ => True)

def join (Y : Family P Ω) (Z : Family P Φ) : Family P (Pair Ω Φ) := Y.sum Z

theorem Offer.join (a : Offer A Y U) (z : Paid highCharge Z (· ≤ ·)) :
    Offer (A.plus Φ) (Marked.join Y Z) (line U Φ) := by
  refine ⟨a.compat.plus _, paid_choice a.paid z,
    ⟨a.meter.some.send Sum.inl_injective (fun _ => True) (fun _ _ _ _ h =>
      DisjointUnionLE.inl h)⟩,?_,?_⟩
  · rintro s _ ⟨x,m,_,rfl⟩
    exact a.live _ _ m
  rintro s _ ⟨x,m,_,rfl⟩
  obtain ⟨p,f,d⟩ := a.swap _ _ m
  exact ⟨p,f,_,d,trivial,rfl⟩

def extra (Y U : Family P Ω) : Family P Ω :=
  ⟨fun s x => Y.on s x ∨ U.on s x,fun h k => k.imp (Y.grow h) (U.grow h)⟩

def paints (Y U : Family P Ω) := join (extra Y U) Y.bottom

theorem Offer.core (a : Offer A Y U) :
    Paint.Bare.Core (paints Y U) (line U (WithBot Ω)) := by
  have d := a.join (bottom_paid a.paid)
  refine ⟨paid_choice (fixed_union a.paid (a.meter.some.paid a.paid.vis)
    (fun _ _ m => m)) (bottom_paid a.paid),?_,d.meter⟩
  rintro s _ ⟨x,m,_,rfl⟩
  exact Or.inr m

def pin (Ω : Type) : Pair Ω (WithBot Ω) := .inr ⊥

theorem Offer.action (a : Offer A Y U) :
    Paint.Bare.Action (A.plus (WithBot Ω)) (line U (WithBot Ω)) (pin Ω) :=
  let h := a.join (bottom_paid a.paid)
  ⟨h.compat,fun k => k,h.live,h.swap⟩

def mark (J : Set β) (R : Patchwork Ω α β) : Patchwork (Pair Ω (WithBot Ω)) α β :=
  R.relabel (fun e => if e ∈ J then Sum.inl (R.φ e) else Sum.inr (WithBot.some (R.φ e)))

omit [Preorder Ω] in
theorem mark_in (R : Patchwork Ω α β) (m : e ∈ J) :
    (mark J R).φ e = Sum.inl (R.φ e) :=
  ite_eq_left m

omit [Preorder Ω] in
theorem mark_out (R : Patchwork Ω α β) (m : e ∉ J) :
    (mark J R).φ e = Sum.inr (WithBot.some (R.φ e)) :=
  ite_eq_right m

theorem unmark (h : (A.plus (WithBot Ω)).flex (mark J R) (mark L T)) :
    matchOn A J R T := by
  obtain ⟨t,v,g,z⟩ := h
  let r := fun e => if e ∈ J then t e else (1 : Spin)
  have eq : SameBase ((A.plus (WithBot Ω)).roll t (mark J R)) (A.roll r R) := by
    refine ⟨rfl,rfl,?_,fun _ _ => rfl⟩
    intro e _
    rw [Motion.μ,Motion.μ]
    by_cases m : e ∈ J
    · rw [mark_in _ m]
      simp only [r,ite_eq_left m]
      rfl
    rw [mark_out _ m]
    simp only [r,ite_eq_right m,Motion.word_one]
    exact (ite_eq_right (fun a => a)).symm
  refine ⟨r,fun _ m => ite_eq_right m,v,g,realizable_transfer z eq
    (isCompletionOf_relabel T _).sameBase.symm ?_ z.1.roots_length z.1.roots_mem⟩
  intro e k
  have d := z.1.φ_le e k
  rw [Motion.φ] at d ⊢
  unfold r
  by_cases m : e ∈ J
  · rw [mark_in _ m] at d
    rw [ite_eq_left m]
    change DisjointUnionLE (Sum.inl (A.act (t e) (R.φ e))) _ at d
    by_cases n : g e ∈ L
    · rw [mark_in _ n] at d
      cases d with | inl b => exact b
    rw [mark_out _ n] at d
    cases d
  rw [mark_out _ m] at d
  rw [ite_eq_right m,A.one]
  change DisjointUnionLE (Sum.inr (WithBot.some (R.φ e))) _ at d
  by_cases n : g e ∈ L
  · rw [mark_in _ n] at d
    cases d
  rw [mark_out _ n] at d
  cases d with | inr b => exact WithBot.coe_le_coe.mp b

#print axioms unmark

end Marked

end Halls

end
end SCG.GMT
