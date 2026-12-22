import HardyGM.FlexSurface
import HardyGM.UniformFee
import HardyGM.Conjunction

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

/-- Generic relative cost of one modification of a marked heart.
Repeated steps multiply at a fixed input size, without iterating the
amplifier at its own output. -/
theorem chargeProof : Tame (fun z => 3^z*(3*z+22)+8*z+128) :=
  ((((Tame.const 3).pow Tame.var).mul (((Tame.const 3).mul Tame.var).add (Tame.const 22))).add
    ((Tame.const 8).mul Tame.var)).add (Tame.const 128)

def weight : Amplifier := chargeProof.upper

theorem weight_bound (z : ℕ) : 3^z*(3*z+22)+8*z+128 ≤ weight z :=
  chargeProof.dominated _

theorem weight_min (z : ℕ) : 128 ≤ weight z :=
  (Nat.le_add_left ..).trans (weight_bound _)

theorem weight_pad {v : ℕ} (p : 0 < v) (z : ℕ) : v+100 ≤ weight z*v := by
  have u := Nat.mul_le_mul_right v (weight_min z)
  omega

def bump (k : ℕ) (F : Fare) : Fare where
  margin := F.margin+1
  steps := F.steps+(k+12)
  initial := F.initial
  gain := F.gain.mul weight

def repeatFee (k : ℕ) (F : Fare) : ℕ → Fare
  | 0 => F
  | n+1 => bump k (repeatFee k F n)

theorem repeat_bounds (k : ℕ) (F : Fare) (n : ℕ) :
    (repeatFee k F n).margin = F.margin+n ∧
    (repeatFee k F n).steps = F.steps+n*(k+12) ∧
    (repeatFee k F n).initial = F.initial ∧
    ∀ t, (repeatFee k F n).gain t = F.gain t*weight t^n := by
  induction n with
  | zero => simp [repeatFee]
  | succ n ih =>
    obtain ⟨a,b,c,g⟩ := ih
    simp only [repeatFee,bump,a,b,c,Nat.succ_mul, Nat.add_assoc,true_and]
    intro t
    change (repeatFee k F n).gain t*weight t = _
    rw [g,Nat.pow_succ,Nat.mul_assoc]

theorem repeat_uniform {K N : ℕ → ℕ} {G : ℕ → Fare} (k : Tame K)
    (n : Tame N) (r : Costs.Uniform G) :
    Costs.Uniform (fun p => repeatFee (K p) (G p) (N p)) := by
  constructor
  · simp only [(repeat_bounds _ _ _).1]
    exact r.margin.add n
  · simp only [(repeat_bounds _ _ _).2.1]
    exact r.steps.add (n.mul (k.add (Tame.const 12)))
  · simp only [(repeat_bounds _ _ _).2.2.1]
    exact r.initial
  obtain ⟨g,u,b⟩ := r.gain
  refine ⟨_,u.mul (weight.tame.pow n.upper.tame),?_⟩
  intro p t l a d
  rw [(repeat_bounds _ _ _).2.2.2]
  exact Nat.mul_le_mul (b p t l a d) ((Nat.pow_le_pow_left (weight.mono d) _).trans
    (Nat.pow_le_pow_right (weight.pos _) ((n.dominated _).trans (n.upper.mono a))))

theorem bump_uniform {K : ℕ → ℕ} {G : ℕ → Fare} (k : Tame K)
    (r : Costs.Uniform G) : Costs.Uniform (fun p => bump (K p) (G p)) :=
  repeat_uniform k (Tame.const 1) r

theorem earlier (v : Ready (bump k F) P M w c) : Ready F P M w c :=
  ⟨v.seen,(Nat.add_le_add_left (Nat.le_succ _) _).trans v.room,v.start,v.seed⟩

theorem enough (v : Ready (bump k F) P M w c) : j+1 ≤ w.top :=
  (Nat.add_le_add_left (Nat.le_add_left ..) _).trans v.room

theorem surplus (G : Fare) {v : ℕ} (p : 0 < v) (z : ℕ) :
    G.gain z*v+100 ≤ (bump k G).gain z*v := by
  change _ ≤ G.gain z*weight z*v
  rw [Nat.mul_comm (G.gain z) (weight z),Nat.mul_assoc]
  exact weight_pad (Nat.mul_pos (G.gain.pos _) p) _

#print axioms repeat_uniform

end Flex
end
end SCG.Hardy
