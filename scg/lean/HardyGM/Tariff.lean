import HardyGM.Flow
import SCGRelative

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

structure Tariff (T : Layers A) where
  steps : ℕ
  gain : Flow T


variable {T : Layers A} {K : ℕ} {V W Y Z : Family Q A} {B₀ L : Flow T} {w : Lane}
  {H C : Tariff T}
open Upper.Layers

theorem Flow.path (F : Flow T) (p : T.Path r x y) : F y ≤ F x := by
  induction p with
  | one e => exact F.mono e
  | more e _ _ ih => exact ih.trans (F.mono e)

theorem Flow.saving (F L : Flow T) (p : T.Path r x y) :
    (F.after.times L) y ≤ (F.before.times L) x := by
  cases p with
  | one e => exact F.edge L e
  | more e _ q => exact ((F.after.times L).path q).trans (F.edge L e)

namespace Tariff
variable (H C : Tariff T)

def none : Tariff T := ⟨0,.unit⟩
def pack : Flow T := .constant 7
def wrap := (Flow.constant 2).times (H.gain.times pack)
def assembly := C.gain.times H.wrap
def row : Tariff T := ⟨1+H.steps+1+C.steps+1,(H.assembly C).after⟩
def lower : Tariff T := ⟨(H.row C).steps+1+H.steps+1,H.wrap.times (H.row C).gain⟩
def iter : ℕ → Tariff T
  | 0 => none
  | n+1 => (iter n).lower C

theorem pack_room (L : Flow T) (x : A) : L x+6 ≤ (pack.times L) x := by
  have h := L.pos x
  change L x+6 ≤ 7*L x
  omega

theorem wrap_room (L : Flow T) (x : A) :
    (H.gain.times (pack.times L)) x+5 ≤ (H.wrap.times L) x := by
  rw [wrap,Flow.assoc,Flow.assoc]
  have a := pack_room L x
  have b := H.gain.covers (pack.times L) x
  change _ ≤ 2*(H.gain.times (pack.times L)) x
  omega

theorem pack_wrap (L : Flow T) (x : A) : (pack.times L) x+5 ≤ (H.wrap.times L) x :=
  (Nat.add_le_add_right (H.gain.covers (pack.times L) x) 5).trans (H.wrap_room ..)

theorem wrap_width (L : Flow T) (x : A) : L x+5 ≤ (H.wrap.times L) x :=
  (Nat.add_le_add_right (pack.covers L x) 5).trans (H.pack_wrap ..)

end Tariff

/-- The inherited cost is bounded by V at the parent. The same comparison
    holds for every child label. A body need only pay a fixed multiplier
    of that common bound. -/
def LocalStep (T : Layers A) (D : Family P A) (R : A → A → Prop)
    (M : P.Pt → ℕ) (w : Lane) (c K : ℕ) (B₀ : Flow T) (C : Tariff T) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {k : ℕ}, k ≤ j+r → ∀ {Q : Frame k} (q : Base P Q)
    (U W Y : Family Q A) (N : Q.Pt → ℕ) (f : A → ℕ) (V : Flow T) (i : ℕ),
    (∀ s, M (q.atP s) ≤ N s) → (∀ x, B₀ x ≤ V x) → (∀ x y, T.edge x y → f y ≤ V x) →
    Posted w c W R N i f → Rooted Y R N f →
    (∀ s x, U.on s x → D.on (q.atP s) x) →
    (∀ s x, U.on s x → T.level x = r) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → W.on s y) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → T.level y = r → Y.on s y) →
    Posted w c U R N (i+C.steps) (C.gain.times V)

def Margin (T : Layers A) (D : Family P A) (R : A → A → Prop)
    (M : P.Pt → ℕ) (w : Lane) (c r : ℕ) (B₀ : Flow T) (H : Tariff T) : Prop :=
  ∀ k, k < j+r → ∀ {Q : Frame k} (q : Base P Q) (Z : Family Q A)
    (N : Q.Pt → ℕ) (L : Flow T) (i : ℕ), (∀ s, M (q.atP s) ≤ N s) →
    (∀ x, B₀ x ≤ L x) → Posted w c Z R N i L →
    Posted w c (T.sectionAt D q r Z) R N (i+H.steps) (H.gain.times L)

#print axioms Tariff.iter
#print axioms Flow.saving

end
end SCG.Hardy
