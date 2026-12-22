import GM.Supply
import GM.MeterMap
import GraphMinor.GM19.Relabel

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

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

namespace Separate

def put (n : ℕ) (x : β) := (some x,n)

theorem put_inj (n : ℕ) : Function.Injective (put (β := β) n) :=
  fun _ _ e => Option.some.inj (congrArg Prod.fst e)

-- Adapted from GraphMinor/GM19/Relabel.lean (ColourScheme.tag, tagMap, tag_disjoint).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem disjoint_map (Ω Ω' : QuasiOrder β) {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (Ω.map (put n) (put_inj n)).E
      (Ω'.map (put m) (put_inj m)).E := by
  rw [disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  exact hnm (congrArg Prod.snd h.symm)

def scheme (χ : ColourScheme S β) (t : Set S → ℕ) : ColourScheme S (Option β × ℕ) where
  isSurface := χ.isSurface
  connected := χ.connected
  Φ := χ.Φ
  Ω2 := χ.Ω2.map (put 0) (put_inj 0)
  Ω3 := χ.Ω3.map (put 1) (put_inj 1)
  ΩS s := (χ.ΩS s).map (put (2 + t s)) (put_inj _)
  shortElem s := put (2 + t s) (χ.shortElem s)
  isWQO_2 := QuasiOrder.map_isWQO _ χ.isWQO_2
  isWQO_3 := QuasiOrder.map_isWQO _ χ.isWQO_3
  isWQO_S s hs := QuasiOrder.map_isWQO _ (χ.isWQO_S s hs)
  short_singleton s hs := by
    change put (2 + t s) '' (χ.ΩS s).E = _
    rw [χ.short_singleton s hs, image_singleton]

/-- `χ` maps to its tagged copy. -/
def mark (χ : ColourScheme S β) (t : Set S → ℕ) : LabelMap χ (scheme χ t) where
  hΦ := rfl
  f2 := put 0
  f3 := put 1
  fS s := put (2 + t s)
  map_2 _ hx := mem_image_of_mem _ hx
  map_3 _ hx := mem_image_of_mem _ hx
  map_S _ _ _ hx := mem_image_of_mem _ hx
  le_2 _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    rwa [put_inj 0 h₁, put_inj 0 h₂]
  le_3 _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    rwa [put_inj 1 h₁, put_inj 1 h₂]
  le_S s _ _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    rwa [put_inj (2 + t s) h₁, put_inj (2 + t s) h₂]

theorem apart (χ : ColourScheme S β) {t : Set S → ℕ}
    (ht : InjOn t χ.Φ.sides) : (scheme χ t).IsDisjoint where
  disj_2_3 := disjoint_map _ _ (by omega)
  disj_2_S _ _ := disjoint_map _ _ (by omega)
  disj_3_S _ _ := disjoint_map _ _ (by omega)
  disj_S_S s₁ h₁ s₂ h₂ hne := disjoint_map _ _ fun h ↦ hne (ht h₁ h₂ (by omega))


variable {T : Palette P χ} {t : Set S → ℕ}

def move : (α ⊕ α) → ((Option α × ℕ) ⊕ (Option α × ℕ))
  | .inl a => .inl (put 0 a)
  | .inr a => .inr (put 1 a)

theorem move_inj : Function.Injective (move (α := α)) := by
  rintro (a|a) (b|b) e <;> simp [move,put] at e <;> rw [e]

def adjust (t : Set S → ℕ) (T : Palette P χ) : Palette P (scheme χ t) where
  main := T.main.send move (fun _ => True)
  rim z := (T.rim z).send (put (2+t z.val)) (fun _ => True)

def account (t : Set S → ℕ) (a : Account T d) : Account (adjust t T) d where
  main := a.main.send move_inj _ (by
    rintro _ _ _ _ (h|h)
    · exact either.left ⟨_,_,rfl,rfl,h⟩
    exact either.right ⟨_,_,rfl,rfl,h⟩)
  slots := a.slots
  rim z := (a.rim z).send (put_inj _) _ (fun _ _ _ _ e => ⟨_,_,rfl,rfl,e⟩)

theorem allowed (t : Set S → ℕ) (g : T.Allows s x) :
    (adjust t T).Allows s ((mark χ t).map x) := by
  refine ⟨?_,?_,?_⟩
  · intro e h i n
    refine ⟨_,g.two e h i n,trivial,?_⟩
    change Sum.inl ((mark χ t).f2 (x.φ e)) = Sum.inl ((mark χ t).col x e)
    rw [LabelMap.col_two _ _ i n]
  · intro e h i n
    refine ⟨_,g.three e h i n,trivial,?_⟩
    change Sum.inr ((mark χ t).f3 (x.φ e)) = Sum.inr ((mark χ t).col x e)
    rw [LabelMap.col_three _ _ i n]
  intro e h u b
  exact ⟨_,g.long e h u b,trivial,((mark χ t).col_border x h u.2.1 b).symm⟩

theorem back (t : Set S → ℕ)
    (h : linear ((mark χ t).map x) ((mark χ t).map y)) : linear x y := by
  obtain ⟨v,f,u⟩ := h
  exact ⟨v,f,(mark χ t).of_map u⟩

#print axioms account
#print axioms back
end Separate

end Paint

end
end SCG.GMT
