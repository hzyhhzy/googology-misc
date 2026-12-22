import HardyGM.Quote
import HardyGM.Fragments
import GM.PivotCut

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

def sizeAt (z : ℕ) (x : ColouredPainting χ) :=
  x.Γ.V.ncard ≤ z ∧ x.Γ.E.ncard ≤ z

def kept (C : Roster P (ColouredPainting χ)) : Roster P (ColouredPainting χ) where
  all := C.all
  part t z L := (C.part t z L).subset (sizeAt z)
  forget := fun h => C.forget h.1
  more := by
    rintro _ _ _ _ _ a b _ _ ⟨p,v,e⟩
    exact ⟨C.more a b p,v.trans a,e.trans a⟩

def cut (K : GM19.Drawing S) (ψ : S' → S) (l : List S) (n : ℕ)
    (C : Roster P (ColouredPainting χ)) (q : Place χ → Prop) : Roster P (Place χ) where
  all := {
    on s x := IsCutPlace χ K ψ l n x ∧ q x ∧ C.all.on s x.P
    grow e u := ⟨u.1,u.2.1,C.all.grow e u.2.2⟩ }
  part t z L := {
    on s x := IsCutPlace χ K ψ l n x ∧ q x ∧ (C.part t z L).on s x.P
    grow e u := ⟨u.1,u.2.1,(C.part t z L).grow e u.2.2⟩ }
  forget := fun h => ⟨h.1,h.2.1,C.forget h.2.2⟩
  more := by
    rintro _ _ _ _ _ a b _ _ ⟨p,v,e⟩
    exact ⟨p,v,C.more a b e⟩

def sliceSize (m n : ℕ) : Amplifier where
  val x := (x+m)*n+x+1
  pos _ := Nat.zero_lt_succ _
  mono _ _ h := Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) h)
  tame := (((Tame.var.add (Tame.const m)).mul (Tame.const n)).add Tame.var).add (Tame.const 1)

theorem slice_large (m n x : ℕ) : x ≤ sliceSize m n x :=
  (Nat.le_add_left ..).trans (Nat.le_succ _)

theorem slice_tame {M N : ℕ → ℕ} (u : Tame M) (v : Tame N) :
    TameOn (fun p => sliceSize (M p) (N p)) := by
  refine ⟨_,(((Tame.var.add u.upper.tame).mul v.upper.tame).add Tame.var).add (Tame.const 1),?_⟩
  intro p t n a b
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add b
    ((u.dominated p).trans (u.upper.mono a))) ((v.dominated p).trans (v.upper.mono a))) b)

variable [Nonempty S']

theorem sliced {x : ColouredPainting χ} (h : sizeAt n x) (s : SheetBound ψ m)
    (g : FrameData χ.Φ x.Γ K ψ) (r : IsAnchored x.Γ K) :
    sizeAt (sliceSize K.V.ncard m n) (fragPainting (a₀ := a₀) d₀ hf flip x g r) := by
  obtain ⟨e,v,_⟩ := painting_count (a := a₀) s d₀ hf flip x g r
  refine ⟨v.trans ?_,e.trans ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.1 _)).trans
      ((Nat.le_add_right ..).trans (Nat.le_succ _))
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.2 _)) h.2).trans
    (Nat.le_succ _)

end PaintCost
#print axioms PaintCost.sliced
#print axioms PaintCost.slice_tame
end
end SCG.Hardy
