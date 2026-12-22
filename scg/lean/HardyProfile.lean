import HardyRamp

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

variable {T : Layers A} {p K i : ℕ} {b : Allowance} {L : Envelope}
  {U W Y Z : Family Q A} {N : Q.Pt → ℕ}

theorem Amplifier.scaling (F G : Amplifier) (L : Envelope) (p : ℕ) :
    (F.mul G).scale L p = F.scale (G.scale L p) p := by
  unfold scale
  congr 1
  exact funext (fun _ => Nat.mul_assoc ..)

structure Profile where
  steps : ℕ
  gain : Amplifier

namespace Profile
variable (H C : Profile)

def none : Profile := ⟨0,Amplifier.const 1⟩
def pack : Amplifier := Amplifier.const 7
def wrap : Amplifier := (Amplifier.const 2).mul (H.gain.mul pack)
def assembly : Amplifier := C.gain.mul H.wrap
def stratum : Profile := ⟨1+H.steps+1+C.steps+1,(H.assembly C).ramp⟩
def lower : Profile := ⟨(H.stratum C).steps+1+H.steps+1,H.wrap.mul (H.stratum C).gain⟩

theorem pack_room (L : Envelope) (p m : ℕ) : L m + 6 ≤ pack.scale L p m := by
  have h := L.pos m
  change L m + 6 ≤ 7*L m
  omega

theorem wrap_room (L : Envelope) (p m : ℕ) :
    H.gain.scale (pack.scale L p) p m + 5 ≤ H.wrap.scale L p m := by
  have a := pack_room L p m
  have u := H.gain.large (pack.scale L p) p m
  rw [wrap,Amplifier.scaling,Amplifier.scaling]
  change _ ≤ 2 * H.gain.scale (pack.scale L p) p m
  omega

theorem pack_wrap (L : Envelope) (p m : ℕ) : pack.scale L p m + 5 ≤ H.wrap.scale L p m :=
  (Nat.add_le_add_right (H.gain.large (pack.scale L p) p m) 5).trans (H.wrap_room ..)

theorem wrap_width (L : Envelope) (p m : ℕ) : L m + 5 ≤ H.wrap.scale L p m :=
  (Nat.add_le_add_right (pack.large L p m) 5).trans (H.pack_wrap ..)

end Profile

def RuleAt (T : Layers A) (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ)
    (K p : ℕ) (b : Allowance) (C : Profile) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {k : ℕ}, k ≤ j+r → ∀ {Q : Frame k} (f : Base P Q)
    (U W Y : Family Q A) (N : Q.Pt → ℕ) (L : Envelope) (i : ℕ),
    (∀ s, M (f.atP s) ≤ N s) →
    AtStage W R N b i (chargeAt T.size L) → Rooted Y R N (chargeAt T.size L) →
    (∀ s x, U.on s x → D.on (f.atP s) x) →
    (∀ s x, U.on s x → T.level x = r) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → W.on s y) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → T.level y = r → Y.on s y) →
    AtStage U R N b (i+C.steps) (payAt T.size (C.gain.scale L p))

def HoldsAt (T : Layers A) (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ)
    (r p : ℕ) (b : Allowance) (H : Profile) : Prop :=
  ∀ k, k < j+r → ∀ {Q : Frame k} (f : Base P Q) (Z : Family Q A)
    (N : Q.Pt → ℕ) (L : Envelope) (i : ℕ), (∀ s, M (f.atP s) ≤ N s) →
    AtStage Z R N b i (chargeAt T.size L) →
    AtStage (T.sectionAt D f r Z) R N b (i+H.steps) (chargeAt T.size (H.gain.scale L p))

#print axioms Amplifier.scaling
#print axioms Profile.wrap_room

end
end SCG.Hardy
