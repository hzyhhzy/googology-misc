import HardyGM.WalletDrop
import GM.Critical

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
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] [T2Space Shat] {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

namespace Wallet

def binary (D : Wallet P χ) : Family P (Stamped α) where
  on s z := D.main.on s (z.1,.inl z.2)
  grow h e := D.main.grow h e

def ternary (D : Wallet P χ) : Family P (Stamped α) where
  on s z := D.main.on s (z.1,.inr z.2)
  grow h e := D.main.grow h e

def binCost (D : Wallet P χ) (z : Stamped α) := D.value (z.1,.inl z.2)
def triCost (D : Wallet P χ) (z : Stamped α) := D.value (z.1,.inr z.2)

structure Turns (D : Wallet P χ) (M : P.Pt → ℕ) (d : ℕ) : Prop where
  same : ∀ s t z y, D.binary.on s z → D.binary.on t y → χ.Ω2.le z.2 y.2
  three : Metered D.ternary (Stamped.rel χ.Ω3.le) M d D.triCost Ω₃

omit [T2Space S] [T2Space Shat] in
theorem Turns.pull (w : D₀.Turns M d) (f : Base P Q) (p : ∀ t, M (f.atP t) ≤ N t) :
    (D₀.pull f).Turns N d :=
  ⟨fun _ _ => w.same _ _,w.three.pull f p⟩

omit [T2Space S] [T2Space Shat] in
theorem Turns.two (w : D₀.Turns M d) :
    Metered D₀.binary (Stamped.rel χ.Ω2.le) M 1 D₀.binCost 1 :=
  homogeneous (fun s x y h e => Or.inl (w.same s s x y h e)) (by decide)

omit [T2Space S] [T2Space Shat] in
theorem Turns.pairs (w : D₀.Turns M d) {t L t' L' : ℕ}
    (u : (D₀.labels t L).Allows s x) (v : (D₀.labels t' L').Allows s' y) : samePairs x y :=
  fun e i a b f l p q => w.same s s' (t,x.φ e) (t',y.φ f) (u.two _ i a b).1 (v.two _ l p q).1

def untag : Stamped (α ⊕ α) → Stamped α ⊕ Stamped α
  | (t,.inl a) => .inl (t,a)
  | (t,.inr a) => .inr (t,a)

omit [T2Space S] [T2Space Shat] in
theorem back {x y : Stamped (α ⊕ α)}
    (e : either (Stamped.rel χ.Ω2.le) (Stamped.rel χ.Ω3.le) (untag x) (untag y)) :
    Stamped.rel (insideRel χ) x y := by
  rcases x with ⟨t,x|x⟩ <;> rcases y with ⟨u,y|y⟩ <;> cases e
  · rename_i h
    exact Stamped.intro fun l => either.left (Stamped.value h l)
  rename_i h
  exact Stamped.intro fun l => either.right (Stamped.value h l)

omit [T2Space S] [T2Space Shat] in
theorem Turns.spend (w : D₀.Turns M d) {z : α}
    (u : Metered (D₀.ternary.rest (Stamped.rel χ.Ω3.le) s (ℓ,z)) (Stamped.rel χ.Ω3.le)
      (carryTo M s n) 0 D₀.triCost a) :
    (D₀.pull (forgetState s)).Spent (carryTo M s n) 2 ℓ (.inr z) (Hessenberg.plus 1 a) := by
  have v := w.two.pull (forgetState s) (N := carryTo M s n)
    (fun _ => le_max_left ..)
  refine (v.sum u).rename untag ?_ ?_ (fun _ _ _ _ _ h => back h)
  · rintro s' ⟨t,x|x⟩ ⟨h,l,q⟩
    · exact h
    exact ⟨h,fun r => q (either.right (Stamped.value r l))⟩
  rintro s' ⟨t,x|x⟩ h <;> exact le_rfl

omit [T2Space S] [T2Space Shat] in
theorem Turns.release {t L : ℕ} (c : D₀.Turns M d) (u : (D₀.labels t L).Allows s x) (g : ℕ) :
    ∃ b < Ω₃, Shown (future s) (carryTo M s (d+L)) b (2*g+3) ∧
      ∀ e ∈ trios x, ∃ a < Ω₃, Upper.reserve g a ≤ b ∧
        (D₀.pull (forgetState s)).Spent (carryTo M s (d+L)) 2 t (.inr (x.φ e)) a := by
  have h := fun e : trios x => u.three _ e.property.1 e.property.2.1 e.property.2.2
  obtain ⟨a,v,w,k⟩ := c.three.finitely (s := s) (n := d+L) (Ω_pos _)
    (fun e : trios x => (t,x.φ e.val)) (fun e => (h e).1) (fun e => Nat.add_le_add_left (h e).2 _)
  have l : Hessenberg.plus 1 a < Ω₃ := Hessenberg.plus_small _ (one_lt_k 2) v
  refine ⟨_,reserve_sharp l g,?_,fun e j => ⟨_,l,le_rfl,c.spend (k ⟨e,j⟩)⟩⟩
  have o := (c.two.pull (forgetState s) (N := carryTo M s (d+L)) (fun _ => le_max_left ..)).shown
  exact ((o.natural w).reserve g).raise (by omega)

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.Turns.release

end
end SCG.Hardy
