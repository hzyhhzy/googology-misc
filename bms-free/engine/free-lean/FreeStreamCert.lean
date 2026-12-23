import FreeRowLECert

/-! One injection for the entire sequence of genuine expansion terms.
The last input column in the test represents a seam, with the old root label. -/
namespace BM.Table.Free.RowLE.Stream
set_option autoImplicit false
variable {h i j k a r : Nat} {P Q : Table h}
variable {L : List Edge} {D : Plan}

def cell (P : Table h) (i r : Nat) := if i = P.n then P.seam r else P.p i r

def tag (P : Table h) (i : Nat) := if i = P.n then P.root else i

def check (P Q : Table h) (D : Plan) (L : List Edge) : Prop :=
  closed L ∧ P.Live ∧ Q.Live ∧ P.n = Q.n ∧ P.root = Q.root ∧
  ∀ i ∈ List.range (P.n+1), 0 < i →
  ∀ r ∈ List.range (h+1), 0 < r → 0 < cell P i r →
     0 < cells D i r ∧ cell Q i (cells D i r) = cell P i r ∧
       (tag P i,r,cells D i r,cell P i r) ∈ L ∧
       ∀ s ∈ List.range (h+1), r < s → 0 < cell P i s → cells D i r < cells D i s

set_option synthInstance.maxSize 2000 in
instance : Decidable (check P Q D L) := by unfold check; infer_instance

theorem cell_lt (l : P.Live) (hi : 0 < i) (hn : i ≤ P.n) (r : Nat) : cell P i r < P.n := by
  unfold cell seam
  split
  · split
    · exact P.lt l.npos _
    exact Nat.lt_trans (P.lt l.pos _) l.lt
  exact Nat.lt_of_lt_of_le (P.lt hi _) hn

theorem check.pair (d : check P Q D L) (hi : 0 < i) (hn : i ≤ P.n) :
    Pair (rules L d.1) (tag P) i (cell P i) (cell Q i) (cells D i) := by
  have u := d.2.2.2.2.2
  simp only [List.mem_range] at u
  have p := u i (by omega) hi
  have b : ∀ r, 0 < cell P i r → r < h+1 := by
    intro r pr
    by_cases z : h<r
    · simp [cell,seam,P.above z] at pr
    omega
  refine ⟨fun r hr pr => (p _ (b _ pr) hr pr).1,
    fun r hr pr => (p _ (b _ pr) hr pr).2.1,?_,
    fun r s hr ht pr ps => (p _ (b _ pr) hr pr).2.2.2 _ (b _ ps) ht ps⟩
  intro r hr pr
  have eq : tag P (cell P i r) = cell P i r :=
    if_neg (Nat.ne_of_lt (cell_lt d.2.1 hi hn r))
  rw [eq]
  exact (p _ (b _ pr) hr pr).2.2.1

def label (P : Table h) (x : Nat) :=
  if x < P.root then x else P.root + (x - P.root) % P.w

theorem label_copy (s : P.root ≤ a) (t : a < P.n) (i : Nat) :
    label P (a+i*P.w) = a := by
  have less : a - P.root < P.w := by unfold w; omega
  have e : a + i*P.w - P.root = a - P.root + i*P.w := by omega
  rw [label,if_neg (by omega : ¬a+i*P.w<P.root),e,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt less]
  omega

theorem label_move (t : a < P.n) (i : Nat) :
    label P (move P.root (i*P.w) a) = tag P a := by
  rw [tag,if_neg (Nat.ne_of_lt t)]
  by_cases s : a < P.root
  · rw [move_lt s,label,if_pos s]
  rw [move_ge (by omega : P.root ≤ a)]
  exact label_copy (by omega) t i

theorem seam_copy (l : P.Live) (bound : i+1 ≤ k) (r : Nat) :
    (P.expand k).p (P.root+(i+1)*P.w) r = move P.root (i*P.w) (P.seam r) := by
  unfold seam
  split
  · rename_i small
    exact l.expand_link bound small
  rename_i big
  rw [l.expand_head bound (Nat.le_of_not_lt big), move_lt (P.lt l.pos _)]

end BM.Table.Free.RowLE.Stream
