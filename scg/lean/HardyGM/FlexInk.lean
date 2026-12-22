import HardyGM.FlexRotation
import HardyGM.CorePeak
import GM.InkReady

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

open LargeCore
variable {p θ K : ℕ} {S : Set GradedSurface} {Y₀ : Family P (CutNode p)}
  {L₀ : Envelope} {x₀ : LargeCore p}

def liveInk (Y : Family P (CutNode p)) : Family P (Stamped (Ink p)) where
  on s x := (Ink.supply Y).on s x.2 ∧ ∀ y, x.2 = .marked y → y.size+1 ≤ x.1
  grow g u := ⟨(Ink.supply Y).grow g u.1,u.2⟩

theorem live_bound (j₀ : j ≤ 3) (a : Rooted Y₀ CutNode.rel M (chargeAt CutNode.size L₀)) :
    Mobile (Ink.action p) (liveInk Y₀) (Core.price L₀) M := by
  have l : κo j ≤ Ω₃ := by
    rcases j₀.eq_or_lt with rfl|v
    · exact le_rfl
    exact (level_lt v).le
  refine ⟨⟨_,l,metered_map a.cap (fun x y => x.2 = Ink.marked y) ?_ ?_⟩,?_,?_⟩
  · rintro s ⟨t,x⟩ ⟨⟨y,⟨h,_⟩,_,e⟩,b⟩
    refine ⟨_,h,e.symm,?_⟩
    exact (L₀.mono (b y e.symm)).trans (Nat.le_mul_of_pos_left _ (by decide))
  · rintro ⟨t,x⟩ ⟨r,z⟩ y v m n d
    change x = _ at m
    change z = _ at n
    subst x z
    exact Or.inl d
  · rintro s ⟨t,x⟩ ⟨⟨v,_,_,e⟩,_⟩
    change _ = x at e
    subst x
    trivial
  rintro s ⟨t,x⟩ ⟨⟨v,⟨h,u,f,b⟩,_,e⟩,a⟩
  change _ = x at e
  subst x
  refine ⟨u,f,⟨Ink.supply_at (v := Ink.turn u v) ⟨b,u.symm,Ink.back f,?_⟩,?_⟩,le_rfl⟩
  · rwa [Ink.undo]
  intro y h
  change Ink.marked (Ink.turn u v) = Ink.marked y at h
  cases h
  exact a v rfl

theorem live_ready (L : Envelope) (d : (Ink.prepared Y₀ K).on s x₀) :
    Cells.Ready (permit (liveInk Y₀) (Core.price L) (peak x₀) (9*L (peak x₀))) (K+1) s x₀ := by
  obtain ⟨a,Hot,b,e⟩ := d
  exact ⟨Hot,b,fun i h => ⟨⟨e i h,(Core.uses a i).2⟩,le_rfl⟩⟩

#print axioms live_bound
#print axioms live_ready

end Flex
end
end SCG.Hardy
