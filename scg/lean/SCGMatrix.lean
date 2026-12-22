import Z2BM4.Source.Foundation.BMS.WellFoundedness

/-! The concrete candidate. Every evaluation in the generation certificate
is performed by the Lean kernel, including the initial diagonal step. -/
namespace SCG.Endpoint
open YesMetaZFC.BMS StabilityFrame

def raw : BMSArray :=
 [[0,0,0], [1,1,1], [2,1,0], [1,1,0], [2,2,1], [3,2,0],
  [2,2,0], [3,3,1], [4,3,0], [3,3,0], [4,4,1], [5,3,0], [4,4,1]]

def Reached (a : BMSArray) : Prop := ∃ b : GeneratedArray, b.val.raw = a

private def crop : Nat → BMSArray → BMSArray
  | 0, a => a
  | k + 1, a => crop k (trimZeroRows (a.take (a.length - 1)))

private theorem Reached.crop {a : BMSArray} (ha : Reached a) (k : Nat) :
    Reached (crop k a) := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih =>
    apply ih
    obtain ⟨⟨b,hb⟩,rfl⟩ := ha
    exact ⟨⟨b.expand 0,hb.expand 0⟩, ExpansionContext.expand_zero_eq_trimmed_take_pred b.raw⟩

private theorem advance {a b : BMSArray} (h : Reached a)
    (n k : Nat) (e : crop k (expand a n) = b) : Reached b := by
  subst b
  apply Reached.crop
  obtain ⟨⟨t,ht⟩,rfl⟩ := h
  exact ⟨⟨t.expand n,ht.expand n⟩,rfl⟩

private def cols (l : List Nat) : BMSArray :=
  l.map fun x => [x/100, (x/10)%10, x%10]

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private theorem start : Reached (seed 4) :=
  ⟨⟨validSeed 4,.seed 4⟩,rfl⟩

private theorem h0 : Reached (cols [0,111,222]) :=
  advance start 2 0 (by decide +kernel)

private theorem h1 : Reached (cols [0,111,221]) :=
  advance h0 1 0 (by decide +kernel)

private theorem h2 : Reached (cols [0,111,220]) :=
  advance h1 1 1 (by decide +kernel)

private theorem h3 : Reached (cols [0,111,211]) :=
  advance h2 1 0 (by decide +kernel)

private theorem h4 : Reached (cols [0,111,210,321]) :=
  advance h3 1 0 (by decide +kernel)

private theorem h5 : Reached (cols [0,111,210,320]) :=
  advance h4 1 0 (by decide +kernel)

private theorem h6 : Reached (cols [0,111,210,310]) :=
  advance h5 1 0 (by decide +kernel)

private theorem h7 : Reached (cols [0,111,210,300]) :=
  advance h6 1 2 (by decide +kernel)

private theorem h8 : Reached (cols [0,111,210,210]) :=
  advance h7 1 0 (by decide +kernel)

private theorem h9 : Reached (cols [0,111,210,200]) :=
  advance h8 1 2 (by decide +kernel)

private theorem h10 : Reached (cols [0,111,210,111]) :=
  advance h9 1 1 (by decide +kernel)

private theorem h11 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,540]) :=
  advance h10 3 0 (by decide +kernel)

private theorem h12 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,641]) :=
  advance h11 1 0 (by decide +kernel)

private theorem h13 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,640]) :=
  advance h12 1 0 (by decide +kernel)

private theorem h14 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,630]) :=
  advance h13 1 0 (by decide +kernel)

private theorem h15 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,620]) :=
  advance h14 1 5 (by decide +kernel)

private theorem h16 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,610]) :=
  advance h15 1 8 (by decide +kernel)

private theorem h17 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,600]) :=
  advance h16 1 11 (by decide +kernel)

private theorem h18 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,530]) :=
  advance h17 1 0 (by decide +kernel)

private theorem h19 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,520]) :=
  advance h18 1 5 (by decide +kernel)

private theorem h20 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,510]) :=
  advance h19 1 8 (by decide +kernel)

private theorem h21 : Reached (cols [0,111,210,110,221,320,220,331,430,330,441,530,500]) :=
  advance h20 1 11 (by decide +kernel)

theorem reached : Reached raw :=
  advance h21 1 1 (by decide +kernel)

def valid : ValidArray where
  raw := raw
  rectangular_eq := by decide +kernel
  trimmed_eq := by decide +kernel

theorem generated : Generated valid := by
  obtain ⟨⟨b,hb⟩,e⟩ := reached
  have eq : b = valid := ValidArray.ext e
  exact eq ▸ hb

def matrix : GeneratedArray := ⟨valid,generated⟩

theorem raw_matrix : matrix.val.raw = raw := rfl

#print axioms SCG.Endpoint.generated

end SCG.Endpoint
