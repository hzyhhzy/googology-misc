import SCGStamp

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
open Scale

namespace Stamp
variable {S : Stamp s}
abbrev Reserve (s : ℕ) := Fin 4 ⊕ (Cell (m s) ⊕ Bool)

def serial : Reserve s → Fin (extra s)
  | .inl x => ⟨grid s + 2 + x.val,by unfold extra; omega⟩
  | .inr (.inl x) => ⟨m s * x.2.val + x.1.val,by
      have a : m s * x.2.val + x.1.val < grid s := Drum.Layout.block_lt x.2.isLt x.1.isLt
      unfold extra; omega⟩
  | .inr (.inr b) => ⟨grid s + b.toNat,by cases b <;> simp [extra]⟩

theorem serial_inj : Function.Injective (serial (s := s)) := by
  have w (x : Cell (m s)) : m s * x.2.val + x.1.val < grid s :=
    Drum.Layout.block_lt x.2.isLt x.1.isLt
  have h (b : Bool) : b.toNat < 2 := by cases b <;> decide
  rintro (x|x|x) (y|y|y) e
  all_goals have v := congrArg Fin.val e; simp only [serial] at v
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · have := w y; omega
  · have := h y; omega
  · have := w x; omega
  · obtain ⟨u,k⟩ := Drum.Layout.block_inj x.1.isLt y.1.isLt v
    exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Fin.ext k) (Fin.ext u)))
  · have := w x; omega
  · have := h x; omega
  · have := w y; omega
  cases x <;> cases y <;> simp_all

def band (x : Reserve s) : Fin (zones s) :=
  Fin.castLE (show extra s ≤ zones s by unfold zones; omega) (serial x)

def level : Reserve s → Fin (size s)
  | .inr (.inl p) => (bands s).y p.1
  | _ => first _

def spot (S : Stamp s) (x : Reserve s) : S.Space :=
  .inl ((level x,column (band x)),0)

theorem spot_close (S : Stamp s) {x y : Reserve s}
    (u : S.panel.dist (S.spot x) (S.spot y) ≤ 2 * defects s) : x = y := by
  have k : Panel.gap (Panel.project (column (band x))) (Panel.project (column (band y))) ≤
      2*defects s := u
  have e := spaced (i := band x) (j := band y) (k.trans (by omega))
  exact serial_inj (Fin.ext (congrArg (@Fin.val (zones s)) e))

theorem spot_inj (S : Stamp s) : Function.Injective S.spot := by
  intro x y e
  exact S.spot_close (by rw [e,Panel.dist_self]; omega)

def free (S : Stamp s) (i : Fin 4) := S.spot (.inl i)
def pay (S : Stamp s) (u : Cell (m s) ⊕ Bool) := S.spot (.inr u)
def noneAt (S : Stamp s) := Set.range S.free
def carry (S : Stamp s) := Set.range S.pay

theorem split (S : Stamp s) : Disjoint S.noneAt S.carry := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  cases S.spot_inj e

theorem free_space (S : Stamp s) : Spaced S.panel.dist (defects s) S.noneAt := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact congrArg S.spot (S.spot_close h)

theorem pay_space (S : Stamp s) : Spaced S.panel.dist (defects s) S.carry := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact congrArg S.spot (S.spot_close h)

theorem room (S : Stamp s) : mass S.noneAt + mass S.carry ≤ extra s := by
  have a := mass.image_le S.free Set.univ
  have b := mass.image_le S.pay Set.univ
  rw [Set.image_univ,mass.all,Fintype.card_fin] at a
  rw [Set.image_univ,mass.all,Fintype.card_sum,Fintype.card_bool] at b
  have e : Fintype.card (Cell (m s)) = grid s := by simp [Cell,grid]
  unfold noneAt carry extra
  omega

#print axioms room
#print axioms spot_close

end Stamp

end
end SCG.Graph.Cylinder
