import HardyGM.PaintInput
import HardyGM.Fare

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


structure LabelBudget (w : Lane) (c : ℕ) (X : I → Labelled χ β)
    (D : Family P I) (M : P.Pt → ℕ) (i : ℕ) (T : Roster P (Place χ)) (π : QuasiOrder β)
    (Y : Family P (Stamped β)) (rate : Stamped β → ℕ) (m : ℕ) (time L z : I → ℕ) : Prop where
  paid : Posted w c Y (Stamped.rel π.le) M i rate
  valid : ∀ s x, Y.on s x → x.2 ∈ π.E
  place : ∀ s x, D.on s x → (T.part (time x) (z x) (L x)).on s (X x).place
  used : ∀ s x, D.on s x → ∀ A ∈ (X x).place.L.arms,
    Y.on s (time x,(X x).label A) ∧ rate (time x,(X x).label A) ≤ L x
  pos : ∀ x, 0 < L x
  size : ∀ s x, D.on s x → m ≤ z x
  arms : ∀ s x, D.on s x → (X x).place.L.arms.ncard ≤ z x
  clock : OrderedSize time z

def compare (rot : Pivot χ.Ω3) (π : QuasiOrder β) (X : I → Labelled χ β) (x y : I) :=
  rot.outline π (X x) (X y)

variable {u₀ : Credit}

def Places (rot : Pivot χ.Ω3) (T : Roster P (Place χ)) (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) :=
  ∀ {k} {Q : Upper.Frame k} (f : Base P Q)
    {β : Type} (π : QuasiOrder β), π.IsWQO →
    ∀ {I : Type} (X : I → Labelled χ β) (D : Family Q I)
    {N : Q.Pt → ℕ} {w : Lane} {c i : ℕ} {Y : Family Q (Stamped β)}
    {rate : Stamped β → ℕ} {time L z : I → ℕ},
    Ready F Q N w c → Active u₀ w c i → (∀ s, M (f.atP s) ≤ N s) →
    LabelBudget w c X D N i (T.pull f) π Y rate (F.initial w.top) time L z →
    Posted w c D (Records (compare rot π X) time) N (i+F.steps) (fun x => F.gain (z x)*L x)

theorem Places.pull (p : Places rot T M u₀ F) (f : Base P Q) :
    Places rot (T.pull f) (M ∘ f.atP) u₀ F := fun g => p (f.thenBase g)

theorem Places.sub {T' : Roster P (Place χ)} (p : Places rot T M u₀ F)
    (a : ∀ t z L s x, (T'.part t z L).on s x → (T.part t z L).on s x) :
    Places rot T' M u₀ F := by
  intro k Q f β π r I X D N w c i Y rate time L z h act v b
  exact p f π r X D h act v ⟨b.paid,b.valid,fun s x d => a _ _ _ _ _ (b.place s x d),
    b.used,b.pos,b.size,b.arms,b.clock⟩

def localFee (F : Fare) (θ : ℕ) : Fare where
  margin := F.margin
  steps := 2+F.steps
  initial := ⟨⟨fun n => F.initial n + patterns θ,fun _ _ h => Nat.add_le_add_right (F.initial.mono h) _,
    fun _ => Nat.add_pos_left (F.initial.pos _) _⟩,F.initial.tame.add (Tame.const _)⟩
  gain := ⟨⟨fun n => F.gain n * 13,fun _ _ h => Nat.mul_le_mul_right 13 (F.gain.mono h),
    fun _ => Nat.mul_pos (F.gain.pos _) (by decide)⟩,F.gain.tame.mul (Tame.const _)⟩

end PaintCost
#print axioms PaintCost.Places.sub
end
end SCG.Hardy
