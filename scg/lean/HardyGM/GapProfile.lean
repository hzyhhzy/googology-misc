import HardyGM.Gaps
import HardyGM.Invoice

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

/-- The index zero designates the initial, low cut. A positive index
    records the size at which a first object was chosen. -/
def space (V : Load) (T : StepRate) (x t : ℕ) :=
  if x = 0 then V.below T t else V.past T x t

def back (V : Load) (T : StepRate) (x : ℕ) :=
  if x = 0 then V.setup T else V.pay T x

theorem space_min (V : Load) (T : StepRate) (x t : ℕ) :
    T (V.size (max t x)) ≤ V.space T x t := by
  by_cases p : x = 0
  · subst x
    simpa only [space,ite_true,Nat.max_zero] using V.below_min T t
  simpa only [space,p,ite_false] using V.past_min T x t

theorem space_size (V : Load) (T : StepRate) (x t : ℕ) :
    V.size t < V.space T x t :=
  (T.up _).trans_le ((T.mono (V.grow (le_max_left _ x))).trans (V.space_min ..))

theorem space_mono (V : Load) (T : StepRate) (x : ℕ) : Monotone (V.space T x) := by
  intro t t' e
  unfold space
  split
  · unfold below
    dsimp only
    have v := T.mono (V.grow e)
    have r := Nat.sub_le_sub_right (Nat.succ_le_succ e) V.floor
    split
    · exact max_le_max (T.room_mono v le_rfl le_rfl r) (T.room_mono v le_rfl le_rfl r)
    exact T.room_mono v le_rfl le_rfl r
  exact T.room_mono (T.mono (V.grow (max_le_max e le_rfl))) le_rfl le_rfl
    (Nat.sub_le_sub_right e x)

theorem space_budget (a : 0 < V.cuffs) (u : x = 0 ∨ V.floor ≤ x)
    (b : x ≤ t) (T : StepRate) : T (V.space T x t) ≤ V.pay T t := by
  unfold space
  split
  · exact below_budget a T t
  exact past_budget (u.resolve_left (by assumption)) b T

theorem space_back (a : 0 < V.cuffs) (f : 0 < V.floor) (u : x = 0 ∨ V.floor ≤ x)
    (T : StepRate) : T (V.space T x x) ≤ V.back T x := by
  rcases u with rfl|v
  · simpa only [space,back,ite_true] using below_setup a f T
  have p : x ≠ 0 := by omega
  simpa only [space,back,p,ite_false] using past_budget v le_rfl T

def factor (V : Load) (T : StepRate) (t : ℕ) := 100*V.pay T t+100

theorem both (l : W.pay T t ≤ n) :
    W.opening T + W.factor T t ≤ 200*n+200 := by
  have a := W.setup_le T t
  unfold opening factor
  omega

theorem Low.fees (h : V.Low W T) (t : ℕ) :
    W.opening T + W.factor T t ≤ 200*V.space T 0 t+200 :=
  both (by simpa only [space,ite_true] using h.below t)

theorem High.fees (h : V.High W T x) (f : 0 < V.floor) (t : ℕ) :
    W.opening T + W.factor T t ≤ 200*V.space T x t+200 := by
  have p := h.ready
  exact both (by simpa only [space,ite_eq_right (show x ≠ 0 by omega)] using h.past t)

end Load
#print axioms Load.space_back
#print axioms Load.High.fees

end
end SCG.Hardy
