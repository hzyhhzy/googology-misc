import HardyGM.FlexAttach
import HardyGM.FlexBridge
import GM.MarkedPrice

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

/-- Keep the admissible cost when several rotations lead to the same letter.
The tag is ignored by the well-quasi-order and by all rotations. -/
structure Tagged (Ω : Type) where
  out : Ω
  fee : ℕ

instance : Preorder (Tagged Ω) := Preorder.lift Tagged.out

instance [WellQuasiOrderedLE Ω] : WellQuasiOrderedLE (Tagged Ω) :=
  ⟨fun f => wellQuasiOrdered_le (Tagged.out ∘ f)⟩

def move (A : Motion Ω) : Motion (Tagged Ω) where
  active x := A.active x.out
  act p x := ⟨A.act p x.out,x.fee⟩
  one x := by simp [A.one]
  comp p q x := by simp [A.comp]
  stays _ _ := A.stays _ _
  still p x h := by simp [A.still p _ h]

theorem move_compat (c : A.Compatible (· ≤ ·)) :
    (move A).Compatible (· ≤ ·) := fun x y e => c x.out y.out e

def atFee (R : Patchwork Ω α β) (v : ℕ) :=
  R.relabel (fun e => (⟨R.φ e,v⟩ : Tagged Ω))

theorem untag {R S : Patchwork Ω α β} {J : Set β}
    (h : matchOn (move A) J (atFee R m) (atFee S n)) :
    A.flex R S := by
  obtain ⟨t,_,v,g,z⟩ := h
  exact ⟨t,v,g,realizable_transfer z ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩ z.1.φ_le z.1.roots_length z.1.roots_mem⟩

def rotated (A : Motion Ω) (Y : Family P (Stamped Ω)) (value : Stamped Ω → ℕ) :
    Family P (Stamped (Tagged Ω)) where
  on s x := ∃ y p, Y.on s (x.1,y) ∧ x.2.out = A.act p y ∧ value (x.1,y) ≤ x.2.fee
  grow e u := by
    obtain ⟨y,p,b,q⟩ := u
    exact ⟨y,p,Y.grow e b,q⟩

def drift (U : Family P (Stamped Ω)) (h : Stamped Ω → ℕ) (ι : Ω ↪o Φ) :
    Family P (Stamped (Tagged Φ)) where
  on s x := ∃ y, U.on s (x.1,y) ∧ x.2.out = ι y ∧ h (x.1,y) ≤ x.2.fee
  grow e u := by
    obtain ⟨y,b,q⟩ := u
    exact ⟨y,U.grow e b,q⟩

def rotationCost (x : Stamped (Tagged Ω)) := max 4 x.2.fee + 8

theorem drift_meter (ι : Ω ↪o Φ) (b : Metered U (Stamped.rel (· ≤ ·)) M d h a) :
    Metered (drift U h ι) (Stamped.rel (· ≤ ·)) M d (fun x => x.2.fee) a := by
  refine metered_map b (fun x y => x.1 = y.1 ∧ x.2.out = ι y.2) ?_ ?_
  · rintro s x ⟨y,e,t,z⟩
    exact ⟨_,e,⟨rfl,t⟩,z⟩
  rintro x y u v ⟨a,b⟩ ⟨e,f⟩ (d|d)
  · left
    change x.2.out ≤ y.2.out
    rw [b,f]
    exact ι.monotone d
  right
  rw [a,e]
  exact d

#print axioms untag
#print axioms drift_meter

end Flex
end
end SCG.Hardy
