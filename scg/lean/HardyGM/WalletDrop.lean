import HardyGM.Funding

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

def cut (D : Wallet P χ) (ℓ : ℕ) (q : α ⊕ α) :=
  D.main.subset (fun z => ℓ < z.1 ∧ ¬insideRel χ q z.2)

def cutRate (D : Wallet P χ) (x : Stamped (α ⊕ α)) := D.value x+1

def Spent (D : Wallet P χ) (M : P.Pt → ℕ) (d : ℕ) (ℓ : ℕ) (q : α ⊕ α) (a : O) :=
  Metered (D.cut ℓ q) (Stamped.rel (insideRel χ)) M d D.cutRate a

omit [T2Space S] [T2Space Shat] in
theorem Spent.pull {q : α ⊕ α} (h : D₀.Spent M d ℓ q a)
    (f : Base P Q) (u : ∀ t, M (f.atP t) ≤ N t) :
    (D₀.pull f).Spent N d ℓ q a :=
  Metered.pull h f u

omit [T2Space S] [T2Space Shat] in
theorem drop {t L : ℕ} (w : Balances D₀ M d a L₀) (p : 0 < a)
    (u : (D₀.labels t L).Allows s x) :
    ∃ b < a, Shown (future s) (carryTo M s (d+L)) b 0 ∧
      ∀ q ∈ Paint.marks x, (D₀.pull (forgetState s)).Spent (carryTo M s (d+L)) 2 t q b := by
  have : Finite (Paint.marks x) := (marks_finite x).to_subtype
  have hq := fun q : Paint.marks x => in_marks u q.property
  obtain ⟨b,v,h,r⟩ := w.main.finitely (s := s) (n := d+L) p
    (fun q : Paint.marks x => (t,q.val)) (fun q => (hq q).1) (fun q => Nat.add_le_add_left (hq q).2 _)
  refine ⟨b,v,h,?_⟩
  intro q a
  refine ((r ⟨q,a⟩).relax (Nat.zero_le 2) (fun _ => le_rfl) (h := D₀.cutRate)
    (fun _ => Nat.le_succ _)).rename id ?_ (fun _ _ _ => le_rfl) (fun _ _ _ _ _ e => e)
  rintro s' y ⟨g,p,k⟩
  exact ⟨g,fun v => k (Stamped.value v p)⟩

omit [T2Space S] [T2Space Shat] in
theorem release {t L : ℕ} (w : Balances D₀ M d a L₀) (v : a < Λ)
    (u : (D₀.labels t L).Allows s x) (g : ℕ) :
    ∃ b < Upper.reserve g a, Shown (future s) (carryTo M s (d+L)) b (2*g+1) ∧
      ∀ q ∈ Paint.marks x, ∃ e < Λ, Upper.reserve g e ≤ b ∧
        (D₀.pull (forgetState s)).Spent (carryTo M s (d+L)) 2 t q e := by
  by_cases p : 0 < a
  · obtain ⟨e,h,a,r⟩ := drop w p u
    refine ⟨_,reserve_strict g h,(a.reserve g).raise (by omega),fun q k => ⟨_,h.trans v,le_rfl,r q k⟩⟩
  refine ⟨0,reserve_pos _ _,⟨fun _ => Hull.zero,fun _ => .zero _⟩,?_⟩
  intro q e
  obtain ⟨b,i,_⟩ := w.main.next (x := (t,q)) (s := s) (in_marks u e).1 le_rfl
  exact (p (bot_le.trans_lt i)).elim

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.release

end
end SCG.Hardy
