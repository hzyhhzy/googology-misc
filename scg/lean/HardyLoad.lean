import HardyResets

namespace SCG.Hardy
open scoped Classical
noncomputable section


/-- A numerical profile for the parameters of the current surface and
    the largest object of each source size that reaches this surface.
    A high step advances the lower bound on all future source sizes. -/
structure Load where
  size : ℕ → ℕ
  cuffs : ℕ
  genus : ℕ
  floor : ℕ
  grow : Monotone size
  input : ∀ t, t ≤ size t
  rim : cuffs ≤ size 0
  base : genus ≤ size 0

namespace Load
variable (V W : Load) (T : StepRate) {x t : ℕ}

def setup := T.room (V.size 0) V.cuffs V.genus 0
def pay (t : ℕ) := T.room (V.size t) V.cuffs V.genus (t+1-V.floor)

theorem setup_size : V.size 0 ≤ V.setup T := T.room_ge ..
theorem pay_size (t : ℕ) : V.size t ≤ V.pay T t := T.room_ge ..

theorem setup_le (t : ℕ) : V.setup T ≤ V.pay T t :=
  T.room_mono (V.grow (Nat.zero_le t)) le_rfl le_rfl (Nat.zero_le _)

theorem pay_mono : Monotone (V.pay T) :=
  fun _ _ l => T.room_mono (V.grow l) le_rfl le_rfl (Nat.sub_le_sub_right
    (Nat.succ_le_succ l) _)

theorem absolute (t : ℕ) : V.pay T t ≤ T.total (V.size t+1) := by
  have e := V.grow (Nat.zero_le t)
  have p := V.input t
  have a := V.rim
  have b := V.base
  exact T.room_mono (Nat.le_succ _) (by omega) (by omega) (by omega)

theorem tame (l : Tame V.size) : Tame (V.pay T) :=
  (T.total_tame.comp (l.add (Tame.const 1))).of_le (V.absolute T)

/-- A low cut has not observed a new object. -/
structure Low : Prop where
  small : ∀ t, W.size t ≤ T (V.size t)
  same : W.floor = V.floor
  less : W.genus < V.genus ∨ (W.genus = V.genus ∧ W.cuffs < V.cuffs)

/-- A high cut has selected a first object at source size x. It may
    reset both surface parameters. -/
structure High (x : ℕ) : Prop where
  ready : V.floor ≤ x
  advance : x < W.floor
  small : ∀ t, x ≤ t → W.size t ≤ T (V.size t)

variable {V W T}

theorem Low.budget (h : V.Low W T) (t d : ℕ) :
    T (T.room (W.size t) W.cuffs W.genus d) ≤ T.room (V.size t) V.cuffs V.genus d := by
  rcases h.less with l|⟨e,l⟩
  · exact T.genus (h.small t) (W.rim.trans ((W.grow (Nat.zero_le t)).trans (h.small t))) l
  rw [e]
  exact T.cuff (h.small t) l

theorem Low.setup (h : V.Low W T) : T (W.setup T) ≤ V.setup T := h.budget 0 0

theorem Low.pay (h : V.Low W T) (t : ℕ) : T (W.pay T t) ≤ V.pay T t := by
  unfold Load.pay
  rw [h.same]
  exact h.budget _ _

theorem High.budget (h : V.High W T x) (l : x ≤ t) :
    T (W.pay T t) ≤ V.pay T t := by
  have v := h.small t l
  have w := (W.grow (Nat.zero_le t)).trans v
  have r := h.ready
  have a := h.advance
  exact T.clock v (W.rim.trans w) (W.base.trans w) (by omega)

theorem High.setup (h : V.High W T x) : T (W.setup T) ≤ V.pay T x :=
  (T.mono (W.setup_le T x)).trans (h.budget le_rfl)

theorem High.pay (h : V.High W T x) (w : W.floor ≤ t) :
    T (W.pay T t) ≤ V.pay T t := h.budget (h.advance.le.trans w)

end Load

#print axioms Load.tame
#print axioms Load.Low.pay
#print axioms Load.High.setup
#print axioms Load.High.pay

end
end SCG.Hardy
