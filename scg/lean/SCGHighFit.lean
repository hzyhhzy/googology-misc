import SCGHigh

namespace SCG.Tower
noncomputable section
open F
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {i j : Idx} {l : F}
structure Fit (x : High) (k : Tier) : Prop where
  valid : k.Valid
  bot : k.floor ≤ x.q
  top : x.q ≤ k.bound+1
  track : ∀ {u : Tier}, u.Prefix k → ∀ {q : ℕ} {a},
    Walk ↑u.floor x.val ↑q a → a.hdTop ≤ u.colour ∧ (a.hdTop = u.colour → q ≤ u.bound)

namespace Fit

theorem base (p : x.q = 2) (h : 2 ≤ n) (c : Ceiling n x.val) : Fit x (.base n) := by
  refine ⟨.base h,x.high,by change x.q ≤ n+1; omega,?_⟩
  intro u l q a w
  cases l
  exact ⟨(shape_coe.mp (w.data x.normal)).cap,w.ceiling c⟩

theorem head (h : Fit x k) :
    x.colour ≤ k.colour ∧ (x.colour = k.colour → x.q ≤ k.bound) :=
  h.track (.refl k) (.root (WithTop.coe_le_coe.mpr h.bot))

theorem cap (h : Fit x k) (l : u.Prefix k) :
    x.colour ≤ u.colour ∧ (x.colour = u.colour → x.q ≤ u.bound) :=
  h.track l (.root (WithTop.coe_le_coe.mpr ((l.floor h.valid).trans h.bot)))

theorem lower (h : Fit x k) (e : x.colour ≠ k.colour) :
    Fit x (k.push x.q x.peak x.colour) := by
  refine ⟨h.valid.push h.bot h.top x.peak_le (h.head.1.lt_of_ne e),le_rfl,
    x.peak_le.trans (Nat.le_succ _),?_⟩
  intro u l q a w
  rcases l.last with rfl|k
  · change Walk ↑x.q x.val ↑q a at w
    exact ⟨w.header_all x.ok x.high,w.peak_bound x.ok x.high⟩
  exact h.track k w

theorem child (h : Fit x k) (m : x.colour = k.colour)
    (e : x.arm b = y.val) : Fit y (k.cut y.q) := by
  have d := (High.rise e).trans (Nat.succ_le_succ (h.head.2 m))
  refine ⟨(k.cut_prefix y.q).valid h.valid,k.cut_floor y.high,Tier.cut_bound h.valid d,?_⟩
  intro u f q a w
  have g := f.trans (k.cut_prefix _)
  apply h.track g
  exact x.arm_walk b (WithTop.coe_le_coe.mpr ((g.floor h.valid).trans h.bot)) (e.symm ▸ w)

#print axioms lower
#print axioms child
end Fit

structure State where
  x : High
  tier : Tier
  ok : Fit x tier

namespace State
def sat (s : State) := s.x.colour = s.tier.colour

def rank (s : State) := 2*s.x.val.count + if s.sat then 0 else 1

def enter (s : State) (e : ¬s.sat) : State :=
  ⟨s.x,s.tier.push s.x.q s.x.peak s.x.colour,s.ok.lower e⟩

def turn (s : State) (m : s.sat) (e : s.x.arm b = y.val) : State :=
  ⟨y,s.tier.cut y.q,s.ok.child m e⟩

theorem enter_sat (s : State) (e : ¬s.sat) : (s.enter e).sat := rfl

theorem enter_decr (s : State) (e : ¬s.sat) : (s.enter e).rank < s.rank := by
  rw [rank,rank,if_neg e,if_pos (s.enter_sat e)]
  exact Nat.lt_succ_self _

theorem turn_decr (s : State) (m : s.sat) (e : s.x.arm b = y.val) : (s.turn m e).rank < s.rank := by
  have a : (s.turn m e).x.val.count < s.x.val.count := by
    change y.val.count < _
    rw [← e]
    exact s.x.below _
  unfold rank
  rw [if_pos m]
  split <;> omega

end State

end
end SCG.Tower
