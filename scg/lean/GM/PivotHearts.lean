import GM.PivotPatch
import GM.PivotArms
import GM.OrbitPrice

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

variable {Φ : Type} [Preorder Φ] {ι : ColourScheme.Colour hd ↪o Φ}
  {R : Motion Φ} {H G : Patchwork Φ S (Set S)}
  {X : Place χ} {new : RootedHypergraph S (Set S) → Set S}

def restrict (X : Place χ) (t : Set S → Spin) (e : Set S) : Spin :=
  if e ∈ X.L.M.edgeSet then t e else 1

theorem changed (a : (M.patch hd).Extends R ι) (t : Set S → Spin)
    (h : IsCompletedHeart hd X ι new H) :
    IsCompletedHeart hd (M.place t X) ι new (R.roll (restrict X t) H) := by
  constructor
  · rw [core]
    exact h.V_eq
  · rw [core,roots]
    exact h.E_eq
  · rw [roots]
    exact h.inj
  · rw [roots,core]
    exact h.fresh
  · exact h.roots
  · rw [core]
    exact h.ends_core
  · exact h.dom_eq
  · rw [core]
    intro e d
    rw [Motion.μ,restrict,ite_eq_left d,h.φ_core _ d,h.μ_core _ d,a.word]
    exact (M.line hd t X.P).μ_eq _ d.1
  · rw [roots]
    intro A d
    rw [Motion.μ,restrict,ite_eq_right (h.fresh _ d),Motion.word_one,h.μ_new _ d]
  · rw [core]
    exact h.Δ_core
  · rw [roots]
    exact h.Δ_new
  rw [core]
  intro e d
  rw [Motion.φ,restrict,ite_eq_left d,h.φ_core _ d,(a _).2]
  exact congrArg ι ((M.line hd t X.P).φ_eq _ d.1)

theorem of_tags {x y : Labelled χ (Φ × Mark)} (a : (M.patch hd).Extends R ι)
    (u : Tags ι H x) (v : Tags ι G y) (h : M.outline (taggedOrder Φ θ) x y) :
    R.flex H G := by
  obtain ⟨r,e,b,c⟩ := u
  obtain ⟨_,e',b',c'⟩ := v
  obtain ⟨t,τ,d,l⟩ := h
  refine ⟨restrict x.place t,simulated_of_outline hd d.lift (changed a t b) b' r ?_ ?_⟩
  · intro U m
    let A := (M.arms t x.place.P).symm U
    have o : A ∈ x.place.L.arms := m
    have q := l A o
    rw [c,c'] at q
    have z : e U.toRootedHypergraph ∉ x.place.L.M.edgeSet := b.fresh _ ⟨A,o,rfl⟩
    rw [Motion.φ,restrict,ite_eq_right z,R.one]
    exact q.1
  intro U m
  let A := (M.arms t x.place.P).symm U
  have o : A ∈ x.place.L.arms := m
  have q := l A o
  rw [c,c'] at q
  obtain ⟨g,_,_,_,_,_,k,_⟩ := d
  change MapsTo (marchMapSubgraph A.π (τ A).π) (H.Δ (e A.toRootedHypergraph)).groupings
    (G.Δ (e' (τ A).toRootedHypergraph)).groupings
  refine mapsTo_of_pattern A.π_nodup (τ A).π_nodup (k A o).1.symm ?_ ?_ q.2
  · rw [b.Δ_new _ ⟨A,o,rfl⟩]
    rfl
  rw [b'.Δ_new _ ⟨τ A,g A o,rfl⟩]
  rfl

theorem price_hearts (hd : χ.IsDisjoint) (h : Priced M b0 L) (θ : ℕ) :
    (M.patch hd).Price b0 (hearts hd L θ) := by
  intro _ Q f Φ _ ι Z z w R _ aM
  refine (h f _ _ (tag_arm z θ)).represent (Tags ι) ?_ (fun _ _ _ _ a b u => of_tags aM a b u)
  rintro s H ⟨a,X,⟨x,⟨m,v⟩,d,e,u⟩,c⟩
  have k := isCompletedHeart_of hd u c
  let t := fun A : Arm x.P.Γ =>
    (H.φ (e A.toRootedHypergraph),marchPattern A.π (H.Δ (e A.toRootedHypergraph)))
  refine ⟨⟨x,t⟩,⟨m,?_⟩,v,e,k,fun _ => rfl⟩
  intro A g
  have l : A.π.length < θ := by
    rw [← A.order_eq]
    exact (x.L.order_le g).trans_lt d
  refine ⟨a (e A.toRootedHypergraph) ?_,marchPattern_mem l _⟩
  rw [k.E_eq]
  exact Or.inr ⟨_,⟨A,g,rfl⟩,rfl⟩

#print axioms price_hearts

end Pivot

end Paint

end
end SCG.GMT
