import HardyGM.Individual

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

namespace Load
variable {V W : Load} {T : StepRate} {t x : ℕ}

/-- A spare cuff is reserved at every node. This gives a positive
    allowance even when there is no smaller topological fragment. -/
def below (V : Load) (T : StepRate) (t : ℕ) :=
  let d := t+1-V.floor
  let u := T (V.size t)
  let a := T.room u (V.cuffs-1) V.genus d
  let b := T.room u (T (V.size 0)) (V.genus-1) d
  if 0 < V.genus then max a b else a

def past (V : Load) (T : StepRate) (x t : ℕ) :=
  T.room (T (V.size (max t x))) (T (V.size x)) (T (V.size x)) (t-x)

theorem below_min (V : Load) (T : StepRate) (t : ℕ) :
    T (V.size t) ≤ V.below T t := by
  unfold below
  dsimp only
  split
  · exact (T.room_ge ..).trans (le_max_left ..)
  exact T.room_ge ..

theorem below_budget (a : 0 < V.cuffs) (T : StepRate) (t : ℕ) :
    T (V.below T t) ≤ V.pay T t := by
  have b : T (T.room (T (V.size t)) (V.cuffs-1) V.genus (t+1-V.floor)) ≤ V.pay T t :=
    T.cuff le_rfl (by omega)
  unfold below
  dsimp only
  split
  · rw [T.mono.map_max]
    exact max_le b (T.genus le_rfl (T.mono (V.grow (Nat.zero_le _))) (by omega))
  exact b

theorem below_setup (a : 0 < V.cuffs) (h : 0 < V.floor) (T : StepRate) :
    T (V.below T 0) ≤ V.setup T := by
  have p := below_budget a T 0
  unfold pay at p
  rwa [show 0+1-V.floor=0 by omega] at p

theorem past_min (V : Load) (T : StepRate) (x t : ℕ) :
    T (V.size (max t x)) ≤ V.past T x t := T.room_ge ..

theorem past_budget (a : V.floor ≤ x) (b : x ≤ t) (T : StepRate) :
    T (V.past T x t) ≤ V.pay T t := by
  unfold past
  rw [max_eq_left b]
  have p := T.mono (V.grow b)
  exact T.clock le_rfl p p (by omega)

theorem Low.below (h : V.Low W T) (t : ℕ) : W.pay T t ≤ V.below T t := by
  unfold Load.pay Load.below
  dsimp only
  rw [h.same]
  rcases h.less with g|⟨e,b⟩
  · rw [ite_eq_left (show 0 < V.genus by omega)]
    exact (T.room_mono (h.small t) (W.rim.trans (h.small 0)) (by omega) le_rfl).trans
      (le_max_right ..)
  have v := T.room_mono (h.small t) (show W.cuffs ≤ V.cuffs-1 by omega)
    e.le (le_rfl : t+1-V.floor ≤ _)
  split
  · exact v.trans (le_max_left ..)
  exact v

theorem High.past (h : V.High W T x) (t : ℕ) : W.pay T t ≤ V.past T x t := by
  have v := h.small x le_rfl
  have a := (W.grow (le_max_left t x)).trans (h.small _ (le_max_right ..))
  have r := h.advance
  exact T.room_mono a (W.rim.trans ((W.grow (Nat.zero_le _)).trans v))
    (W.base.trans ((W.grow (Nat.zero_le _)).trans v)) (by omega)

end Load
#print axioms Load.below_budget
#print axioms Load.past_budget
#print axioms Load.Low.below
#print axioms Load.High.past

end
end SCG.Hardy
