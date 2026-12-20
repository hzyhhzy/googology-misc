import BMPivot
/-! Exact deletion of the first d copies for a first-row violation. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}

def deleteStrip (P G : Table h) (d : Nat) :=
  P.stitch (P.take (G.root-1)) (G.root-1+d*G.w)

structure Stripped (P Q X C G : Table h) (d : Nat) : Prop extends Pivot P X C G d where
  one : G.top = 1
  slot : Slot P Q (G.root-1) h (G.root-1+d*G.w) (G.root-1)

theorem Pivot.strip_at (w : Pivot P X C G d) (hs : G.top = 1) :
    Stripped P (P.deleteStrip G d) X C G d := by
  have h := w.anchor'
  have h1 : (P.take (G.root-1)).n = G.root-1 := by rw [take_n];omega
  have f := (w.behind_sibling hs).slot (Q := P.take (G.root-1)) (by omega)
    (fun _ _ e => P.take_p e.le _)
  rw [h1] at f
  exact ⟨w,hs,f⟩

namespace Stripped

theorem result (w : Stripped P Q X C G d) : Q.Ordinary := by
  have q := w.slot
  have h1 := w.live.pos
  have h2 := w.anchor'
  have h0 : 0 < h := Nat.lt_of_lt_of_le w.live G.top_le
  have same : ∀ i, i ≤ G.root-1 → ∀ r, Q.p i r = P.p i r :=
    fun _ hi _ => common_initial q.common.symm hi _
  apply q.flip.ordinary w.original (by rw [←q.common];exact w.original.take _) _ (by
    rw [← same _ (Nat.le_refl _)];exact .one _ _ _)
  intro hq
  rw [q.first (by have := q.size;omega),
    show G.root-1+d*G.w+1=G.root+d*G.w by omega,w.first w.one]
  have c := w.original G.root (Nat.le_of_lt h2) 0
  rw [P.base] at c
  exact c.same fun _ _ hi => same _ hi _

theorem fresh (w : Stripped P Q X C G d) : Pre (X.quotient G d) Q := by
  have l := w.detach_sibling w.one
  apply w.slot.parallel l w.beginX
  rw [←l.common,←w.slot.common]
  exact w.beginX.small (by have := w.anchor;omega)

theorem rank [R : Rank h] (w : Stripped P Q X C G d) : P ≈ʳ Q :=
  (w.strip w.one w.beginX).absorb w.sibling w.slot w.original.marked w.result.marked w.fresh

theorem up (w : Stripped P Q X C G d) : P ≺ₗ Q := by
  obtain ⟨_,f⟩ := w.raised
  exact ((f.leftExt w.beginX).rightExt w.fresh).lex

theorem short (w : Stripped P Q X C G d) : Q.n < P.n := by
  have := w.slot.size
  have := w.lt
  omega

end Stripped
end BM.Table
