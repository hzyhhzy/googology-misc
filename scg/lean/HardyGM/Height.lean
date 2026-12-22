import HardyGM.FiniteCuts

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

open Elementary (const var)

theorem piece_low {g m : ℕ → ℕ} (b : Elementary g) (q : Elementary m) :
    Elementary (fun n => pieceLimit (g n) (m n)) := by
  have one := const 1
  have a := b.add one
  have d := (const 2).mul q
  have l := (((const 4).mul q).add one).pow d
  exact a.mul (a.mul ((l.add one).pow d))

theorem label_low {g m v s : ℕ → ℕ} (a : Elementary v) (b : Elementary s)
    (h : Elementary g) (q : Elementary m) :
    Elementary (fun n => labelCap (v n) (s n) (g n) (m n)) := by
  have one := const 1
  have d := a.add one
  have y := (b.add one).mul (d.mul (d.mul (const 4)))
  have z := (piece_low h q).exp.add one
  exact (q.add one).mul (q.exp.mul ((y.pow q).mul z))

theorem feature_low : Elementary (fun n => featureCap n n n n n n) := by
  have v := ((const 2).mul var).add var
  have m := v.add ((const 3).mul var)
  exact (label_low var var v m).mul (const 2)

theorem cap_le {a b c v s n m : ℕ} (u : a ≤ m) (l : b ≤ m) (p : c ≤ m)
    (x : v ≤ m) (y : s ≤ m) (z : n ≤ m) :
    featureCap a b c v s n ≤ featureCap m m m m m m := by
  unfold featureCap labelCap tagCap pieceLimit
  gcongr <;> apply Nat.succ_le_of_lt <;> positivity

def featureHeight := feature_low.choose

theorem common_features (hS : IsSurface S) [ConnectedSpace S] {a b c n m : ℕ}
    (e : S ≃ₜ SurfaceModel a b c) (Φ : Frame S)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (hv : Φ.V.ncard ≤ m) (hs : Φ.sides.ncard ≤ m) (hn : n ≤ m) :
    ∃ U : Set (GM19.Drawing S), U.Finite ∧ U.ncard ≤ tower featureHeight m ∧
      ∀ K, IsFeature Φ K → K.V.ncard + K.E.ncard ≤ n → ∃ H ∈ U, FeatureEquiv Φ H K := by
  obtain ⟨U,t,r,p⟩ := finite_features hS e Φ n
  exact ⟨U,t,r.trans ((cap_le ha hb hc hv hs hn).trans (feature_low.choose_spec m)),p⟩

#print axioms common_features

end Rates.Features
end
end SCG.Hardy
