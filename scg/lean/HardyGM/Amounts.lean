import HardyGM.Natural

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

variable {b₀ : Charge}

theorem Short.internal (h : Short d a) (v : a < Λ) : Short (d+1) (Upper.internal a).start := by
  have w : Named (2^d+0+1) (Buchholz.psi ⊤ a) := Named.collapse h (.base v)
  apply w.more
  have r : 0 < 2^d := Nat.two_pow_pos _
  rw [Nat.pow_succ];omega

theorem Short.reserve (h : Short d a) (r : ℕ) : Short (d+2*r+1) (Upper.reserve r a) := by
  induction r generalizing a d with
  | zero => exact (Short.unit d).add h
  | succ r ih =>
    rw [Upper.reserve,show d+2*(r+1)+1 = (d+1)+2*r+1+1 by omega]
    exact (ih (h.natural h)).add_one

theorem Short.number (n : ℕ) : Short n (n : O) := by
  induction n with
  | zero => rw [Nat.cast_zero];exact .zero _
  | succ n ih => rw [Nat.cast_succ]; exact ih.add_one

theorem Short.join (h : Short d a) (u : a < κo (k+1)) (l : k+1 ≤ d)
    (w : Short d b) : Short (d+2) (tupleKey k a b) :=
  (h.psi (.base u) l).add (w.more (by omega))

theorem Short.increment (b : Bool) (l : n ≤ d) : Short (d+1) (Upper.increment b n) := by
  cases b
  · exact (Short.cardinal l).more (Nat.le_succ _)
  exact (Short.cardinal l).internal (below_limit _)

theorem Shown.visible (v : Shown P M b₀.start n) : Visible b₀ P := v.ctrl

theorem Shown.internal (h : Shown P M a d) (u : a < Λ) :
    Shown P M (Upper.internal a).start (d+1) :=
  ⟨internal_vis h.ctrl u,fun s => (h.short s).internal u⟩

theorem Shown.reserve (h : Shown P M a d) (r : ℕ) :
    Shown P M (Upper.reserve r a) (d+2*r+1) := by
  refine ⟨fun s => reserve_name r (h.ctrl s),fun s => ?_⟩
  exact ((h.short s).reserve r).more (by omega)

theorem Shown.natural (h : Shown P M a d) (e : Shown P M b k) :
    Shown P M (Hessenberg.plus a b) (max d k+1) := by
  refine ⟨fun s => Hessenberg.controlled (h.ctrl s) (e.ctrl s),fun s => ?_⟩
  exact ((h.short s).more (by omega : M s+d ≤ M s + max d k)).natural
    ((e.short s).more (by omega))

theorem Shown.limit (h : Shown P M b₀.start d) (n : ℕ) :
    Shown P M (Upper.limit b₀ n) (max d n+2) := by
  refine ⟨fun s => Visible.name h.ctrl s n,fun s => ?_⟩
  exact ((h.short s).more (by omega : M s + d ≤ M s+max d n+1)).add
    (Short.increment _ (by omega))

theorem Priced.fee_limit (h : Priced D R (fee (Upper.limit b₀ n) j) M d f) :
    Priced D R (Upper.limit b₀ (max n (j+3)+1)) M d f :=
  h.enlarge (limit_fee b₀ n j) le_rfl

theorem Priced.raise_limit (h : Priced D R (Upper.limit b₀ n) M d f) (l : n ≤ k) :
    Priced D R (Upper.limit b₀ k) M d f :=
  h.enlarge (limit_mono l) le_rfl

#print axioms Shown.reserve
#print axioms Shown.limit
#print axioms Priced.fee_limit

end
end SCG.Hardy
