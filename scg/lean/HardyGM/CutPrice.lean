import HardyGM.SheetPrice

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

open Rates.Features Topology GM11
variable {S' : Type} [TopologicalSpace S'] [T2Space S'] [T2Space S]
  {K : GM19.Drawing S} {ψ : S' → S} {l : List S}
  {a₀ : α} {Γ : GM19.Painting S} {d₀ : FrameData χ.Φ Γ K ψ}
  {hf : IsFeature χ.Φ K} {flip : Set S' → Bool} {m : ℕ}
  {C : Roster P (ColouredPainting χ)}

omit [T2Space S] in
theorem subPrice {πL : Place χ → List S}
    (a : Check T (rot.SubMatch πL) M u₀ F) : SubPrice rot πL T M u₀ F := by
  intro k Q f β π h I X D N w c i Y rate time L z r act m b
  exact a f (fun x => (X x).place) D r act m ⟨b.place,b.pos,b.size,b.clock⟩

def sliceFee (F : Fare) (m n : ℕ) : Fare :=
  revise F (sliceSize m n) (Amplifier.const 1 (by decide))

theorem slice_uniform {F : ℕ → Fare} {K L : ℕ → ℕ}
    (a : Costs.Uniform F) (b : Tame K) (d : Tame L) :
    Costs.Uniform (fun p => sliceFee (F p) (K p) (L p)) :=
  a.revise (slice_tame b d) (TameOn.fixed _)

variable [Nonempty S']

theorem place_bound (a₀ : α) (hf : IsFeature χ.Φ K)
    (off : ∀ x y : S', ψ x = ψ y → ψ x ∉ K.U → x = y)
    (d : ∀ x : Place χ, IsCutPlace χ K ψ l n x → FrameData χ.Φ x.P.Γ K ψ)
    (q : Place χ → Prop) (sheets : SheetBound ψ m)
    (h : ∀ x (e : IsCutPlace χ K ψ l n x) (flip : Set S' → Bool),
      IsPaperFlip χ.Φ K ψ (d x e).pull.frag.isSurface flip →
      ∃ B : Roster P (ColouredPainting (fragScheme χ a₀ (d x e) hf flip)),
        (∀ y (v : IsCutPlace χ K ψ l n y), q y → ∀ t z L s,
          ((kept C).part t z L).on s y.P →
          (B.part t (sliceSize K.V.ncard m z) L).on s
            (fragPainting (d x e) hf flip y.P (d y v) v.anchored)) ∧
        Check (kept B) (Pivot.flex (χ := fragScheme χ a₀ (d x e) hf flip) rot) M u₀ F) :
    ReadyPlaces rot (cut K ψ l n (kept C) q) M u₀ (subFee (sliceFee F K.V.ncard m) l.length) := by
  constructor
  · have w : IsWellBehavedPlaces {x | IsCutPlace χ K ψ l n x ∧ q x} :=
      wellBehaved_of_fragment ψ hf l n a₀ off d q
        (fun seq _ e flip _ => static_seq (fun i =>
          fragPainting (a₀ := a₀) (d _ (e 0)) hf flip (seq i).P (d _ (e i)) (e i).anchored))
    apply IsWellBehavedPlaces.mono w
    rintro x ⟨s,a,b,_⟩
    exact ⟨a,b⟩
  suffices u : Check (cut K ψ l n (kept C) q) (rot.SubMatch (fun _ => l)) M u₀
      (sliceFee F K.V.ncard m) from
    fun {k Q} f => SubPrice.outline (T := cut K ψ l n (kept C) q) (πL := fun _ => l)
      (subPrice u) (fun _ _ e => ⟨le_rfl,e.1.arms_π⟩) f
  by_cases p : ∃ x, IsCutPlace χ K ψ l n x
  case neg =>
    intro f I X D N w c i time L z r act u b
    exact Posted.empty (fun _ _ e => p ⟨_,(b.on _ _ e).1⟩)
  obtain ⟨x,e⟩ := p
  obtain ⟨flip,v⟩ := (d x e).exists_flip
  obtain ⟨B,r,a⟩ := h _ e _ v
  refine Check.map a _ _ (slice_large _ _) (fun y w => ∃ u : IsCutPlace χ K ψ l n y,
    w = fragPainting (d x e) hf flip y.P (d y u) u.anchored) ?_ ?_
  · rintro t z L s y ⟨u,g,b⟩
    refine ⟨_,⟨?_,sliced (a₀ := a₀) (d₀ := d x e) (hf := hf) (flip := flip)
      b.2 sheets (d y u) u.anchored⟩,u,rfl⟩
    change (B.part t _ (1*L)).on s _
    rw [one_mul]
    exact r y u g _ _ _ _ b
  rintro Y Z _ _ ⟨j,rfl⟩ ⟨k,rfl⟩ g
  exact Pivot.from_fragment off d j k v g

end PaintCost
#print axioms PaintCost.place_bound
end
end SCG.Hardy
