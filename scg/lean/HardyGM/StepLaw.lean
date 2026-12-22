import HardyGM.GapProfile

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

open TreesOf
namespace Costs
variable {F G : Fare} {U V : ℕ → Fare} {u v : Amplifier} {K : ℕ → ℕ}

variable {u₀ : Credit} {I : Type} {D : Family P I} {time z L : I → ℕ}
  {C C' : Roster P A} {w : Lane} {X : I → A}

variable {T : StepRate} {W W' : Load} {t x : ℕ}

theorem FitsFee.start (a : FitsFee F G) (w : j ≤ k) (p : d ≤ e) :
    startup F j d ≤ startup G k e := by
  have r := Nat.add_le_add w a.margin
  have h := (a.initial _).trans (G.initial.mono r)
  have g := Nat.add_le_add (Nat.add_le_add p (Nat.add_le_add_right r 3)) h
  exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add g r) 32)
    a.steps) _

theorem FitsFee.item (a : FitsFee F G) (w : j ≤ k) (p : d ≤ e) :
    multiplier F j d ≤ multiplier G k e :=
  (a.gain _).trans (G.gain.mono (Nat.add_le_add
    ((a.initial _).trans (G.initial.mono (Nat.add_le_add w a.margin))) p))

structure StepLaw (u : Amplifier) (T : StepRate) : Prop where
  large : ∀ n, 200*n+200 ≤ u n
  enter : ∀ n, u n+startup (ceiling u n) n (u n) ≤ T n
  each : ∀ n, multiplier (ceiling u n) n (u n) * u n ≤ T n

theorem exists_step (v : Amplifier) :
    ∃ (u : Amplifier) (T : StepRate), StepLaw u T ∧ ∀ n, v n ≤ u n := by
  have h := v.tame.max (((Tame.const 200).mul Tame.var).add (Tame.const 200))
  let u := h.upper
  have r := ceiling_uniform u
  have s := u.tame.add (max_start r Tame.var u.tame)
  have g := (max_mul r Tame.var u.tame).mul u.tame
  obtain ⟨T,k⟩ := StepRate.upper (s.max g)
  exact ⟨u,T,⟨fun n => (le_max_right ..).trans (h.dominated n),
    fun n => (le_max_left ..).trans (k n),fun n => (le_max_right ..).trans (k n)⟩,
    fun n => (le_max_left ..).trans (h.dominated n)⟩

theorem StepLaw.id_le (r : StepLaw u T) (n : ℕ) : n ≤ u n := by
  have := r.large n
  omega

theorem StepLaw.le (r : StepLaw u T) (n : ℕ) : u n ≤ T n :=
  (Nat.le_add_right ..).trans (r.enter n)

theorem StepLaw.size (r : StepLaw u T) (W : Load) (x : ℕ) :
    OrderedSize (Slip.time (A := A)) (fun w => u (W.space T x w.time)) :=
  ⟨Slip.clock,fun t => u (W.space T x t),u.mono.comp (W.space_mono ..),
    fun t => (W.input t).trans ((W.space_size T x t).le.trans (r.id_le _)),fun _ => rfl⟩

theorem StepLaw.loan (r : StepLaw u T) (h : W.Low W' T) (t : ℕ) :
    W'.opening T + W'.factor T t ≤ u (W.space T 0 t) :=
  (h.fees _).trans (r.large _)

theorem StepLaw.advance (r : StepLaw u T) (h : W.High W' T x) (f : 0 < W.floor) (t : ℕ) :
    W'.opening T + W'.factor T t ≤ u (W.space T x t) :=
  (h.fees f _).trans (r.large _)

end Costs
#print axioms Costs.exists_step
#print axioms Costs.StepLaw.loan
#print axioms Costs.StepLaw.advance

end
end SCG.Hardy
