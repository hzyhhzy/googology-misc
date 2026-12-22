import HardyGM.FlexRotation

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

def roster (𝓕 : ℕ → Set (Form α β)) (v : Monotone 𝓕)
    (U : Family P (Stamped Ω)) (h : Stamped Ω → ℕ) :
    Roster P (PartialPatchwork Ω α β) where
  all := tracked (allOf P Ω) (⋃ z, 𝓕 z)
  part t z L := tracked (permit U h t L) (𝓕 (Costs.stretch z))
  forget := by
    rintro t z L s X ⟨W,m,f,u,b,g⟩
    refine ⟨W,mem_iUnion.mpr ⟨_,m⟩,f,u,b,?_⟩
    intro e d
    obtain ⟨y,_,l⟩ := g e d
    exact ⟨y,trivial,l⟩
  more := by
    rintro _ _ _ _ _ l j s X ⟨W,m,f,u,b,g⟩
    refine ⟨W,v (Costs.stretch.mono l) m,f,u,b,?_⟩
    intro e d
    obtain ⟨y,⟨a,t⟩,o⟩ := g e d
    exact ⟨y,⟨a,t.trans j⟩,o⟩

theorem roster_static [Nonempty β] (v : Monotone 𝓕)
    (b : Rated (⋃ z, 𝓕 z)) :
    WellBehaved (support (roster 𝓕 v U h).all) :=
  b.tracked_static

def startup (k : ℕ) : Amplifier :=
  ⟨⟨fun _ => k+Nat.card Spin+1,fun _ _ _ => le_rfl,fun _ => Nat.succ_pos _⟩,Tame.const _⟩

def rosterFee (k : ℕ) (F : Fare) : Fare where
  margin := F.margin
  steps := 2+F.steps
  initial := higher F.initial (startup k)
  gain := Amplifier.mul
    ⟨⟨fun n => F.gain (Costs.stretch n),
      fun _ _ l => F.gain.mono (Costs.stretch.mono l),fun _ => F.gain.pos _⟩,
      F.gain.tame.comp Costs.stretch.tame⟩ weight

theorem roster_uniform {K : ℕ → ℕ} {G : ℕ → Fare}
    (k : Tame K) (g : Costs.Uniform G) :
    Costs.Uniform (fun p => rosterFee (K p) (G p)) := by
  have t : TameOn (fun p => startup (K p)) :=
    TameOn.constant ((k.add (Tame.const (Nat.card Spin))).add (Tame.const 1))
      (fun p _ => le_rfl)
  exact ⟨g.margin,(Tame.const 2).add g.steps,g.initial.hi t,
    g.gain.stretch_by.mul (TameOn.fixed _)⟩

theorem ready_roster (v : Ready (rosterFee k F) P M w c) :
    Ready F P M w c ∧ k ≤ c ∧ Nat.card Spin ≤ c := by
  have b : max (F.initial w.top) (k+Nat.card Spin+1) ≤ c := v.seed
  exact ⟨⟨v.seen,v.room,v.start,(le_max_left ..).trans b⟩,by omega,by omega⟩

theorem roster_clock
    (g : Budgeted w c H D M i Y value ((rosterFee k F).initial w.top) time L z)
    (a : OrderedSize time z) :
    Clocked k F w D time (fun x => weight (z x)*L x) (fun x => Costs.stretch (z x))
      := by
  have l (n : ℕ) : n ≤ Costs.stretch n := (Nat.le_add_right ..).trans (stretch_le n)
  refine ⟨a.post Costs.stretch.mono l,fun x => Nat.mul_pos (weight.pos _) (g.pos _),?_,?_⟩
  · intro s x d
    have b : max (F.initial w.top) (k+Nat.card Spin+1) ≤ z x := (g.size _ _ d).1
    exact ((le_max_left ..).trans b).trans (l _)
  intro s x d
  have b : max (F.initial w.top) (k+Nat.card Spin+1) ≤ z x := (g.size _ _ d).1
  exact le_trans (by omega : k ≤ z x) (l _)

#print axioms roster_uniform
#print axioms roster_clock

end Flex
end
end SCG.Hardy
