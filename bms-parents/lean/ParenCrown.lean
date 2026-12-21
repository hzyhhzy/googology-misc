import ParenStoreTree
/-!
An auxiliary last column. Keep the low rows at i, put u
at row r and clear the higher part. Its first seam inherits the
high part of u. Both formulas use absolute parent addresses.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


def capAt (P : Table h) (i r u : Nat) := (P.take i).weaken r u

def inheritAt (P : Table h) (i r u : Nat) := (P.capAt i r u).lower

structure Crown (P : Table h) (i r u : Nat) : Prop where
  mp : P.Marked
  pos : 0 < u
  lt : u < i
  le : i ≤ P.n
  row : 0 < r
  hh : r ≤ h
  path : Chain P (r-1) i u

namespace Crown

theorem low (w : Crown P i r u) (t : Chain P (r-1) u v) (hv : 0 < v) :
    Crown P i r v :=
  ⟨w.mp,hv,Nat.lt_of_le_of_lt t.le w.lt,w.le,w.row,w.hh,w.path.trans t⟩

theorem nt (w : Crown P i r u) : (P.take i).n = i := Nat.min_eq_left w.le

theorem n (w : Crown P i r u) : (P.capAt i r u).n = i := w.nt

theorem hit (w : Crown P i r u) : (P.capAt i r u).p i r = u := by
  have e := weaken_at (show u < (P.take i).n by rw [w.nt];exact w.lt) w.row w.hh
  rw [w.nt] at e;exact e

theorem above (w : Crown P i r u) (hs : r < s) : (P.capAt i r u).p i s = 0 := by
  have e := (P.take i).weaken_high u hs
  rw [w.nt] at e;exact e

theorem prior (w : Crown P i r u) (hj : j < i) (s : Nat) :
    (P.capAt i r u).p j s = P.p j s := by
  rw [capAt,weaken_fixed _ _ (by rw [w.nt];omega) (.inl (by rw [w.nt];omega)),
    P.take_p (Nat.le_of_lt hj)]

theorem beforeRow (w : Crown P i r u) (hs : s < r) :
    (P.capAt i r u).p i s = P.p i s := by
  rw [capAt,weaken_fixed _ _ (by rw [w.nt];omega) (.inr hs),P.take_p (Nat.le_refl _)]

theorem top (w : Crown P i r u) : (P.capAt i r u).top = r :=
  weaken_top (by rw [w.nt];exact w.lt) w.pos w.row w.hh

theorem live (w : Crown P i r u) : (P.capAt i r u).Live := by
  unfold Live;rw [w.top];exact w.row

theorem root (w : Crown P i r u) : (P.capAt i r u).root = u := by
  rw [w.live.root_eq,w.top,w.n,w.hit]

theorem mark (w : Crown P i r u) : (P.capAt i r u).Marked :=
  (w.mp.take _).aim (by rw [w.nt];exact w.lt) w.row w.hh
    (by rw [w.nt];exact w.path.cut (P.take_pre _) (Nat.le_of_eq w.nt.symm))

theorem size (w : Crown P i r u) : (P.inheritAt i r u).n = i := w.live.lower_n.trans w.n

theorem old (w : Crown P i r u) (hj : j < i) (s : Nat) :
    (P.inheritAt i r u).p j s = P.p j s := by
  rw [inheritAt,lower_old (by rw [w.n];exact hj : j < (P.capAt i r u).n),w.prior hj]

theorem under (w : Crown P i r u) (hs : s < r) :
    (P.inheritAt i r u).p i s = P.p i s := by
  have e := w.live.lower_parent (show s < (P.capAt i r u).top by rw [w.top];exact hs)
  rw [w.n,w.beforeRow hs] at e;exact e

theorem high (w : Crown P i r u) (hs : r ≤ s) :
    (P.inheritAt i r u).p i s = P.p u s := by
  have e := w.live.lower_inherit (show (P.capAt i r u).top ≤ s by rw [w.top];exact hs)
  rw [w.n,w.root,w.prior w.lt] at e;exact e

theorem tipMark (w : Crown P i r u) : (P.inheritAt i r u).Marked :=
  w.mark.lower_table

theorem common (w : Crown P i r u) : Common (P.inheritAt i r u) (P.take i) :=
  ⟨w.size.trans w.nt.symm,fun _ hj _ => by
    rw [w.size] at hj;rw [w.old hj,P.take_p (Nat.le_of_lt hj)]⟩

theorem eq (w : Crown P i r u) :
    P.inheritAt i r u = P.take i ↔ P.Tie (r-1) u i := by
  have := w.row
  constructor
  · intro e s hs
    rw [←w.high (by omega : r ≤ s),e,P.take_p (Nat.le_refl _)]
  intro v
  apply w.common.eq
  intro s _
  rw [w.size,w.nt,P.take_p (Nat.le_refl _)]
  rcases Nat.lt_or_ge s r with lt|ge
  · exact w.under lt
  rw [w.high ge,v s (by omega)]

theorem isCap (w : Crown P i r u) (ht : (P.take i).top = r)
    (act : P.p i r = u) : P.take i = P.capAt i r u := by
  apply Table.ext (w.nt.trans w.n.symm)
  intro j _ hj s _ _
  rw [w.nt] at hj
  rcases Nat.eq_or_lt_of_le hj with e|lt
  · subst j
    rcases Nat.lt_trichotomy s r with l|e|g
    · rw [w.beforeRow l,P.take_p (Nat.le_refl _)]
    · rw [e,w.hit,P.take_p (Nat.le_refl _),act]
    rw [w.above g]
    have e := top_zero (by rw [ht];exact g : (P.take i).top < s)
    rwa [w.nt] at e
  rw [w.prior lt,P.take_p hj]

end Crown

theorem Skip.crown (w : Skip P x b r u) : Crown P b r u :=
  ⟨w.mp,w.ux,w.ub,Nat.le_trans (Nat.le_of_lt w.bx) w.le,by have := w.row;omega,w.hh,w.bu⟩

theorem Skip.lastCrown (w : Skip P x b r u) : Crown P x r u :=
  ⟨w.mp,w.ux,Nat.lt_trans w.ub w.bx,w.le,by have := w.row;omega,w.hh,w.xb.trans w.bu⟩

end BM.Table
