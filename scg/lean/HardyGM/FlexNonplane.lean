import HardyGM.FlexSite
import HardyGM.FlexCore
import HardyGM.FlexCombine
import HardyGM.Outer
import HardyGM.BareSharp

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

open Rates

def window (p : ℕ) :=
  let θ := shellThreshold p
  max (shellSurface p) (2*θ+3+exceptions θ+1)

def tariff (p : ℕ) :=
  max (allowance (shellThreshold p)) (max (shellCount p) (cellCount (2*window p+2)))

theorem exceptions_tame : Tame exceptions := by
  have q := Tame.var.pow (Tame.const 2)
  exact ((((Tame.const 2).mul q).add (Tame.const 1)).add q).add q

theorem window_tame : Tame window :=
  shellSurface_tame.max (((((Tame.const 2).mul shellThreshold_tame).add
    (Tame.const 3)).add (exceptions_tame.comp shellThreshold_tame)).add (Tame.const 1))

theorem tariff_tame : Tame tariff :=
  (allowance_tame.comp shellThreshold_tame).max (shellCount_tame.max
    (cell_tame.comp (((Tame.const 2).mul window_tame).add (Tame.const 2))))

def totalFee (G : ℕ → Fare) (p : ℕ) :=
  outerFee (tariff p) (shellThreshold p)
    (bump (tariff p) (hallFee (tariff p) (G (window p))))

theorem total_uniform {G : ℕ → Fare} (a : Costs.Uniform G) :
    Costs.Uniform (totalFee G) :=
  outer_uniform tariff_tame shellThreshold_tame
    (repeat_uniform tariff_tame (Tame.const 4) (a.compose window_tame))

theorem all_nonplane {G : ℕ → Fare} (a : ∀ m, Sharp m (G m)) (p : ℕ) :
    Branch p (fun x => ¬GMT.planar x) (totalFee G p) := by
  obtain ⟨T,l,f,b,h,shell⟩ := shells_tame p
  exact nonplanar_rate (k := tariff p) l f shell (le_max_left ..)
    (Sharp.gathered_test (m := window p) (a (window p)) f (b.trans ((le_max_left ..).trans (le_max_right ..)))
      (fun X e => (h X e).more (le_max_left ..)) (le_max_right ..)
      ((le_max_right ..).trans (le_max_right ..)))

theorem nonplane : NonplaneRate := by
  obtain ⟨F,u,h⟩ := BareRate.sharp
  exact ⟨_,total_uniform u,fun p _ => all_nonplane h p⟩

theorem of_plane (a : PlaneRate) :
    scgOrdinal = bmsOrdinal ∧ ScaleEq lengthSCG hardy ∧ ScaleEq lengthSSCG hardy :=
  finish a nonplane

#print axioms nonplane
#print axioms of_plane

end Flex
end
end SCG.Hardy
