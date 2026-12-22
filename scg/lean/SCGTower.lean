import SCGHighFit
import SCGBelow

namespace SCG.Tower
noncomputable section
open F Graph Graph.Unfolding
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {s c d : State} {h : Fin 4} {i j : Idx} {l : F}
def outlet (b : Bool) : Fin 4 := if b then 2 else 1

theorem outlet_inj : Function.Injective outlet := by
  intro a b; cases a <;> cases b <;> decide

theorem outlet_ne (b : Bool) : outlet b ≠ 3 := by cases b <;> decide

inductive Step (s : State) : Fin 4 → State → ℕ → Prop
  | enter (e : ¬s.sat) : Step s 3 (s.enter e) s.tier.inner
  | turn {x : High} {b : Bool} (m : s.sat) (e : s.x.arm b = x.val) :
      Step s (outlet b) (s.turn m e) (s.tier.width x.q)

namespace Step
theorem unique (a : Step s h c p) (f : Step s h d q) : c = d ∧ p = q := by
  cases a with
  | enter l =>
    generalize r : (3 : Fin 4) = v at f
    cases f with
    | enter => exact ⟨rfl,rfl⟩
    | turn m => exact (l m).elim
  | @turn x b m e =>
    generalize r : outlet b = v at f
    cases f with
    | enter l => exact (l m).elim
    | @turn y b' _ t =>
      obtain rfl := outlet_inj r
      obtain rfl := High.inj (e.symm.trans t)
      exact ⟨rfl,rfl⟩

theorem pos (a : Step s h c w) : h ≠ 0 := by
  cases a with
  | enter => decide
  | @turn _ b => cases b <;> decide

theorem decr (a : Step s h c w) : c.rank < s.rank := by
  cases a with
  | enter e => exact s.enter_decr e
  | turn m e => exact s.turn_decr m e

theorem level (g : Step s h c w) : c.tier.Incoming c.x.q w := by
  cases g with
  | enter => exact Tier.Incoming.push ..
  | turn m e => exact Tier.Incoming.of_cut s.ok.valid ((High.rise e).trans (Nat.succ_le_succ (s.ok.head.2 m)))

theorem four (g : Step s h c w) : 4 ≤ w := by
  cases g with
  | enter => exact lt_of_le_of_lt s.tier.three s.tier.grows
  | @turn x b m e =>
    exact lt_of_le_of_lt (s.tier.cut x.q).three ((s.tier.cut x.q).wire_gt x.q)

theorem fits (g : Step s h c w) : w ≤ s.tier.inner := by
  cases g with
  | enter => exact le_rfl
  | turn m e => exact (Tier.width_lt s.ok.valid ((High.rise e).trans (Nat.succ_le_succ (s.ok.head.2 m)))).le

theorem boundary (g : Step s h c w) (l : k.inner < w) :
    k.Deep s.tier ↔ k.Deep c.tier := by
  cases g with
  | enter => exact Tier.boundary_up _ _ _ _ _ l
  | turn m e => exact Tier.boundary_down k s.ok.valid ((High.rise e).trans (Nat.succ_le_succ (s.ok.head.2 m))) l

theorem preserve (g : Step s h c w) (a : k.Incoming p n) (l : n ≤ w)
    (t : Tier.Above p k s.tier) (e : p ≤ s.x.q) :
    Tier.Above p k c.tier ∧ p ≤ c.x.q ∧ Seen ↑p s.x.val c.x.val := by
  cases g with
  | enter => exact ⟨t.more e,e,High.root_seen e⟩
  | @turn x b m d =>
    obtain ⟨z,y⟩ := a.preserve s.ok.valid ((High.rise d).trans (Nat.succ_le_succ (s.ok.head.2 m))) x.high l t
    refine ⟨z,y,s.x.arm_seen b (WithTop.coe_le_coe.mpr e) ?_⟩
    rw [d]
    exact High.root_seen y

end Step

structure Link (s : State) where
  port : Fin 4
  dst : State
  w : ℕ
  step : Step s port dst w

theorem Link.inj : Function.Injective (Link.port (s := s)) := by
  rintro ⟨i,x,w,m⟩ ⟨j,y,v,n⟩ e
  obtain rfl : i = j := e
  obtain ⟨rfl,rfl⟩ := m.unique n
  rfl

instance (s : State) : Fintype (Link s) :=
  letI := Finite.of_injective Link.port (Link.inj (s := s))
  Fintype.ofFinite _

def machine : Unfolding Link where
  next _ a := a.dst
  rank := State.rank
  decrease _ a := a.step.decr
  thin _ := False

abbrev Pos := machine.Pos
abbrev Half := machine.Half
abbrev root := machine.start
instance (s : State) : Nonempty (Pos s) := ⟨root s⟩

#print axioms Step.preserve
#print axioms machine

end
end SCG.Tower
