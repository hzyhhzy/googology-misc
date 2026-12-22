import SCGStampGrid

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
open Scale

namespace Stamp
variable {S : Stamp s}
variable {V W I L : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {a : S.Space → V} {d : Axis I L} {π : W → I} {i : I} {t : Set W}
def length (s : ℕ) := 2*span s

theorem arc_room (s : ℕ) : stride s * extra s + length s * m s ≤ size s := by
  have a : extra s + 2*Scale.grid s ≤ zones s + 1 := by unfold zones Scale.cap; omega
  have b := Nat.mul_le_mul_left (stride s) a
  have x : stride s * (extra s + 2*Scale.grid s) =
      stride s * extra s + length s * m s := by
    rw [Nat.mul_add,Scale.grid,length,span]; ac_rfl
  rw [x] at b
  unfold size; omega

def coordinate (i : Fin S.chords) (r : Fin (length s)) : Fin (size s) :=
  ⟨stride s * extra s + (length s * i.val + r.val),by
    have w := Drum.Layout.block_lt (i.isLt.trans_le S.chords_le) r.isLt
    have := arc_room s
    omega⟩

def arc (S : Stamp s) (i : Fin S.chords) (r : Fin (length s)) : Cell (size s) :=
  (first _,coordinate (S := S) i r)

theorem arc_inj {i j : Fin S.chords} {r t : Fin (length s)} (e : S.arc i r = S.arc j t) :
    i = j ∧ r = t := by
  have h : stride s * extra s + (length s * i.val + r.val) =
      stride s * extra s + (length s * j.val + t.val) :=
    congrArg (fun x : Cell (size s) => x.2.val) e
  obtain ⟨p,q⟩ := Drum.Layout.block_inj r.isLt t.isLt (Nat.add_left_cancel h)
  exact ⟨Fin.ext p,Fin.ext q⟩

theorem arc_joined (S : Stamp s) (i : Fin S.chords) : Joined Grid (Set.range (S.arc i)) := by
  have u : 0 < length s := by have := span_big s; unfold length; omega
  rw [← Set.image_univ]
  refine (line_connected (⟨0,u⟩ : Fin (length s))).image _ ?_
  intro x _ y _ h
  refine Or.inr (Or.inl ⟨rfl,?_⟩)
  simp only [arc,coordinate,Consecutive] at *
  omega

def cord (S : Stamp s) (i j : Fin S.chords) (b : Bool) : S.Ends := Sum.inl (i,j,b)

theorem cord_foot (S : Stamp s) (i j : Fin S.chords) (b : Bool) :
    ∃ r, S.panel.foot (S.cord i j b) false = (S.arc i r,0) := by
  have g : 2*j.val + b.toNat < 2*m s := by
    have y := j.isLt.trans_le S.chords_le
    have t : b.toNat ≤ 1 := by cases b <;> decide
    omega
  have e : stride s * (2*j.val + b.toNat) < length s := by
    refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left g (show 0 < stride s by
      have := stride_pos s; omega)) ?_
    unfold length span; ac_rfl
  refine ⟨⟨_,e⟩,Prod.ext (Prod.ext rfl (Fin.ext ?_)) rfl⟩
  change stride s * (extra s + (2*(m s*i.val + j.val)+b.toNat)) =
    stride s * extra s + (length s*i.val + stride s*(2*j.val + b.toNat))
  simp only [length,span,Nat.mul_add]
  ac_rfl

#print axioms cord_foot

end Stamp

end
end SCG.Graph.Cylinder
