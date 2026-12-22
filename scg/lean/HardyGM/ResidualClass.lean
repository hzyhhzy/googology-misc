import HardyGM.Charges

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

def Included (C₀ C : Roster P (ColouredPainting χ)) :=
  ∀ t z L s x, (C₀.part t z L).on s x → (C.part t z L).on s x

omit [T2Space S] [T2Space Shat] in
theorem Included.filter (C : Roster P (ColouredPainting χ)) (p : ColouredPainting χ → Prop) :
    Included (C.filter p) C :=
  fun _ _ _ _ _ e => e.1

omit [T2Space S] [T2Space Shat] in
theorem Repair.sub {test' : TangleDatum cap χ → Prop}
    (h : Repair rot C hd M u₀ F θ test)
    (a : Included C₀ C) (b : ∀ d, test' d → test d) :
    Repair rot C₀ hd M u₀ F θ test' := by
  obtain ⟨U,p,v⟩ := h
  exact ⟨U,p,fun _ _ _ _ _ e k => v _ _ _ _ _ (a _ _ _ _ _ e) (b _ k)⟩

omit [T2Space S] in
theorem Trials.sub (h : Trials rot C hd M u₀ F cap x B triples)
    (a : Included C₀ C) :
    Trials rot C₀ hd M u₀ F cap x B triples := by
  intro n l v g ω p q
  have h := h n l v g ω p q
  exact ⟨h.rep.sub a (fun _ k => k),fun i r => (h.dist i r).sub a (fun _ k => k),
    fun i r => (h.free i r).sub a (fun _ k => k),
    fun i r => (h.side i r).sub a (fun _ k => k),
    fun i r u => (h.inside i r u).sub a (fun _ k => k)⟩

omit [T2Space S] in
theorem Below.sub (h : Below rot C M u₀ F cap B) (a : Included C₀ C) :
    Below rot C₀ M u₀ F cap B := by
  intro v t k Q f
  refine Check.sub (C := (kept C).filter (fun x => ¬Wide cap v x))
    (C' := (kept C₀).filter (fun x => ¬Wide cap v x)) (R := rot.flex) (h v t) ?_ f
  exact fun _ _ _ _ _ e => ⟨⟨a _ _ _ _ _ e.1.1,e.1.2⟩,e.2⟩

def early (cap : IsCappedSurface S Shat) (m : ℕ) (triples : Bool) (x : ColouredPainting χ) :=
  ¬Wide cap (stageBound m 0) x ∨ triples = true ∧ ¬(trios x).Nonempty

def reduced (C : Roster P (ColouredPainting χ)) (rot : Pivot χ.Ω3)
    (cap : IsCappedSurface S Shat) (m : ℕ) (triples : Bool) (x : ColouredPainting χ) :=
  C.filter (fun y => ¬early cap m triples y ∧ ¬rot.flex x y)

def Protected (C : Roster P (ColouredPainting χ)) (x : ColouredPainting χ) (triples : Bool) :=
  ∀ t z L s y, (C.part t z L).on s y →
    Together {x,y} ∧ (triples = true → Companions y.Γ ∧ samePairs x y)

theorem separated (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (ha : a₀ ≤ m) (hb : b₀ ≤ m) (b : ¬early cap m triples x)
    (u : Protected C x triples) : Away rot (reduced C rot cap m triples x) x triples := by
  refine ⟨firm rot cap e ha hb (not_not.mp fun a => b (.inl a)),?_⟩
  intro t z L s y w
  obtain ⟨r,k⟩ := u _ _ _ _ _ w.1
  exact ⟨r,w.2.2,fun g => ⟨not_not.mp (fun v => b (.inr ⟨g,v⟩)), k g⟩,
    firm rot cap e ha hb (not_not.mp fun v => w.2.1 (.inl v))⟩

end PaintCost
#print axioms PaintCost.Trials.sub
#print axioms PaintCost.separated

end
end SCG.Hardy
