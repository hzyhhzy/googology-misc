import GM.Subdivide

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

theorem num_below (j n : ℕ) : (n : O) < κo (j+1) := by
  induction n with
  | zero => rw [Nat.cast_zero];exact Ω_pos _
  | succ n e =>
    rw [Nat.cast_succ]
    exact Ω_principal _ e (one_lt_k j)

theorem num_control {X : Set O} (n : ℕ) : Hull Λ X n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact Hull.zero
  | succ n e =>
    rw [Nat.cast_succ]
    exact e.add (Hull.one (Ω_pos _))

theorem pair_control {X : Set O} (ha : Hull Λ X a) (hb : Hull Λ X b)
    (h : a < κo (k+1)) : Hull Λ X (tupleKey k a b) :=
  (ha.psi (h.trans (below_limit _)).le (.base h)).add hb

namespace Slots

variable {I J : Type} {Q : Frame j} {L : Slots P I} {M : Slots Q J}
  {n g r n' g' r' : ℕ}

def side (L : Slots P I) (n : ℕ) := tupleKey (j+1) L.value n
def rim (L : Slots P I) (r n : ℕ) := tupleKey (j+2) r (L.side n)
def costOf (L : Slots P I) (g r n : ℕ) := tupleKey (j+3) g (L.rim r n)

theorem side_small : L.side n < κo (j+3) := tuple_small (num_below _ _)
theorem rim_small : L.rim r n < κo (j+4) := tuple_small side_small

theorem small (L : Slots P I) (g r n : ℕ) :
    L.costOf g r n < κo (j+6) :=
  (tuple_small (a := ↑g) (j := j+3) (rim_small (L := L) (r := r) (n := n))).trans
    (level_lt (by omega))

theorem named (L : Slots P I) (g r n : ℕ) (s : P.Pt) :
    Hull Λ (P.names s) (L.costOf g r n) :=
  pair_control (num_control g) (pair_control (num_control r)
    (pair_control (L.ctrl s) (num_control n) L.bound) (num_below _ _)) (num_below _ _)

theorem genus (d : g' < g) : M.costOf g' r' n' < L.costOf g r n :=
  tuple_lt (num_below ..) rim_small (Nat.cast_lt.mpr d)

theorem cuffs (d : r' < r) : M.costOf g r' n' < L.costOf g r n :=
  add_lt_add_right (tuple_lt (num_below ..) side_small (Nat.cast_lt.mpr d)) _

theorem sides (d : M.value < L.value) : M.costOf g r n' < L.costOf g r n :=
  add_lt_add_right (add_lt_add_right (tuple_lt L.bound (num_below ..) d) _) _

theorem shorts (e : M.value = L.value) (d : n' < n) : M.costOf g r n' < L.costOf g r n := by
  unfold costOf rim side tupleKey
  rw [e]
  exact add_lt_add_right (add_lt_add_right (add_lt_add_right (Nat.cast_lt.mpr d) _) _) _

#print axioms small
#print axioms named
#print axioms sides

end Slots

end
end SCG.Upper
