import HardyGM.PaintingStep
import GM.Normalize
import GM.Marks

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


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

structure Wallet (P : Upper.Frame j) (χ : ColourScheme S α) where
  main : Family P (Stamped (α ⊕ α))
  rim : χ.Φ.longSides → Family P (Stamped α)
  value : Stamped (α ⊕ α) → ℕ
  rate : χ.Φ.longSides → Stamped α → ℕ

variable {D₀ : Wallet P χ}

namespace Wallet

def permit (Y : Family P (Stamped A)) (v : Stamped A → ℕ) (t L : ℕ) : Family P A where
  on s a := Y.on s (t,a) ∧ v (t,a) ≤ L
  grow e u := ⟨Y.grow e u.1,u.2⟩

def labels (D : Wallet P χ) (t L : ℕ) : Palette P χ where
  main := permit D.main D.value t L
  rim i := permit (D.rim i) (D.rate i) t L

def pull (D : Wallet P χ) (f : Base P Q) : Wallet Q χ :=
  ⟨D.main.pull f,fun i => (D.rim i).pull f,D.value,D.rate⟩

omit [T2Space S] [T2Space Shat] in
theorem raise {t L L' : ℕ} (v : L ≤ L') (a : (D₀.labels t L).Allows s x) :
    (D₀.labels t L').Allows s x := by
  refine ⟨?_,?_,?_⟩
  · intro e h i w
    have p := a.two e h i w
    exact ⟨p.1,p.2.trans v⟩
  · intro e h i w
    have p := a.three e h i w
    exact ⟨p.1,p.2.trans v⟩
  intro e h i w
  have p := a.long e h i w
  exact ⟨p.1,p.2.trans v⟩

def rosterFor (D : Wallet P χ) (A : Set (ColouredPainting χ)) (W : Load) :
    Roster P (ColouredPainting χ) where
  all := { on _ x := x ∈ A, grow := fun _ h => h }
  part t z L := {
    on s x := x ∈ A ∧ (D.labels t L).Allows s x ∧
      W.floor ≤ t ∧ sizeAt (W.size t) x ∧ sizeAt z x
    grow := by
      intro s s' x h a
      exact ⟨a.1,((D.labels t L).accepted A).grow h ⟨a.1,a.2.1⟩ |>.2,a.2.2⟩ }
  forget := fun h => h.1
  more := by
    rintro _ _ _ _ _ i j _ _ ⟨h,e,f,b,k,l⟩
    exact ⟨h,raise j e,f,b,k.trans i,l.trans i⟩

omit [T2Space Shat] in
theorem aligned_size (v : sizeAt n x) (a : aligned χ x y) : sizeAt n y := by
  obtain ⟨g,_,r⟩ := a
  unfold sizeAt
  rw [r.V,r.E_eq]
  exact ⟨(ncard_image_le x.Γ.finite_V).trans v.1,(ncard_image_le x.Γ.finite_edges).trans v.2⟩

omit [T2Space Shat] in
theorem closed (D : Wallet P χ) (W : Load) (h : IsPaintingClass χ A₀) :
    stable (D.rosterFor A₀ W) := by
  rintro t z L s x y ⟨k,d,a,b,c⟩ p
  obtain ⟨g,u,v⟩ := p
  exact ⟨h.image_mem x k _ _ u v,d.image u v,a,aligned_size b ⟨g,u,v⟩,
    aligned_size c ⟨g,u,v⟩⟩

omit [T2Space S] [T2Space Shat] in
theorem allowed (h : (ledger (D₀.rosterFor A₀ W)).on s p) :
    p.val ∈ A₀ ∧ (D₀.labels p.time p.price).Allows s p.val ∧ W.floor ≤ p.time ∧
      sizeAt (W.size p.time) p.val := by
  obtain ⟨_,a,b,c,d,_⟩ := h
  exact ⟨a,b,c,d⟩

omit [T2Space S] [T2Space Shat] in
theorem site (D : Wallet P χ) (h : Together A₀) (c : 0 < W.cuffs) (b : 0 < W.floor)
    (q : triples = true → ∀ x ∈ A₀, Companions x.Γ)
    (w : triples = true → ∀ s p s' p', (ledger (D.rosterFor A₀ W)).on s p →
      (ledger (D.rosterFor A₀ W)).on s' p' → samePairs p.val p'.val) :
    Site (D.rosterFor A₀ W) W triples := by
  refine ⟨c,b,?_,?_⟩
  · intro s p a
    obtain ⟨j,v,r,d⟩ := allowed a
    exact ⟨r,d,j,v,r,d,d⟩
  intro s p s' p' a e
  have u := (allowed a).1
  have v := (allowed e).1
  refine ⟨?_,fun i => ⟨q i _ v,w i _ _ _ _ a e⟩⟩
  rcases h with r | ⟨o,k⟩
  · exact Or.inl r
  refine Or.inr ⟨o,fun x z => k x ?_⟩
  rcases z with rfl | rfl
  · exact u
  exact v

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.site

end
end SCG.Hardy
