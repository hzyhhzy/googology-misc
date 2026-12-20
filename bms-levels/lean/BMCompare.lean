import BMLex
/-!
Local comparison at a return pair. The internal address y ≥ a of the
earlier subtree is read as y + (b-a), so comparisons are on absolute
addresses in the coordinate system of the later subtree. If the earlier
tree ends first, its first escaping edge loses to any continuing edge.
-/
namespace BM
set_option autoImplicit false
variable {u d i j x y : Nat}

@[simp] theorem move_le_iff : move u d i ≤ move u d j ↔ i ≤ j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact Nat.not_lt_of_ge h (move_mono (Nat.lt_of_not_le h'))
  intro h
  rcases Nat.eq_or_lt_of_le h with e | l
  · simp [e]
  exact Nat.le_of_lt (move_mono l)

@[simp] theorem move_eq_iff : move u d i = move u d j ↔ i = j := by
  rw [Nat.le_antisymm_iff, move_le_iff, move_le_iff, ← Nat.le_antisymm_iff]

theorem move_chain (hij : i ≤ j) (hju : j ≤ u) (x : Nat) :
    move j (u-j) (move i (j-i) x) = move i (u-i) x := by
  unfold move
  split <;> split <;> omega

theorem move_right (hi : i ≤ u) (hj : u ≤ j) (x d : Nat) :
    move i (j+d-i) x = move u d (move i (j-i) x) := by
  unfold move
  split <;> split <;> omega

theorem move_both (hi : u ≤ i) (hj : i ≤ j) (x d : Nat) :
    move (i+d) (j+d-(i+d)) (move u d x) = move u d (move i (j-i) x) := by
  unfold move
  repeat' first | split | omega

namespace Table
variable {h a b c k r s t : Nat} {P Q : Table h}

structure Pair (P : Table h) (r a b : Nat) : Prop where
  row : r < h
  pos : 0 < a
  lt : a < b
  le : b ≤ P.n
  path : Chain P r b a
  eq : P.p a (r+1) = P.p b (r+1)

def Lead (P : Table h) (r a b : Nat) : Prop :=
  ∀ s, r < s → (∀ j, r < j → j < s → P.p b j = P.p a j) → P.p b s ≤ P.p a s

def Tie (P : Table h) (r a b : Nat) : Prop :=
  ∀ s, r < s → P.p b s = P.p a s

def Stream (P : Table h) (b t : Nat) : Prop :=
  ∀ u, 0 < u → u ≤ t → b ≤ P.p (b+u) 1

def Match (P : Table h) (a b t : Nat) : Prop :=
  ∀ u, 0 < u → u < t → ∀ j, 0 < j →
    P.p (b+u) j = move a (b-a) (P.p (a+u) j)

def Rival (P : Table h) (a b : Nat) : Prop :=
  ∀ t, 0 < t → b+t ≤ P.n → Stream P b t → Match P a b t →
  ∀ s, 0 < s → (∀ j, 0 < j → j < s →
    P.p (b+t) j = move a (b-a) (P.p (a+t) j)) →
    P.p (b+t) s ≤ move a (b-a) (P.p (a+t) s)

structure InOrder (P : Table h) (r a b : Nat) : Prop where
  lead : P.Lead r a b
  next : P.Tie r a b → P.Rival a b

def Ordered (P : Table h) (i : Nat) : Prop :=
  ∀ ⦃r a b⦄, i ≤ a → P.Pair r a b → P.InOrder r a b

structure Good (P : Table h) : Prop where
  ordinary : P.Ordinary
  order : P.Ordered 0

theorem Pair.pre (d : P.Pair r a b) (p : Pre P Q) : Q.Pair r a b :=
  ⟨d.row,d.pos,d.lt,Nat.le_trans d.le p.le,d.path.pre p d.le, by
    rw [← p.eq d.le, ← p.eq (Nat.le_trans (Nat.le_of_lt d.lt) d.le),d.eq]⟩

theorem InOrder.pre (g : Q.InOrder r a b) (p : Pre P Q) (ab : a ≤ b) (hb : b ≤ P.n) :
    P.InOrder r a b := by
  have ha := Nat.le_trans ab hb
  constructor
  · intro s hs e
    rw [p.eq ha,p.eq hb]
    apply g.lead s hs
    intro j hj hj'
    rw [← p.eq ha, ← p.eq hb,e j hj hj']
  intro e t ht hbt st mt s hs er
  rw [p.eq hbt,p.eq (by omega : a+t ≤ P.n)]
  apply g.next _ t ht (Nat.le_trans hbt p.le) _ _ s hs
  · intro j hj hj'
    rw [← p.eq hbt,← p.eq (by omega : a+t ≤ P.n),er j hj hj']
  · intro j hj
    rw [← p.eq ha,← p.eq hb,e _ hj]
  · intro u hu hu'
    rw [← p.eq (by omega : b+u ≤ P.n)]
    exact st u hu hu'
  · intro u hu hu' j hj
    rw [← p.eq (by omega : b+u ≤ P.n),← p.eq (by omega : a+u ≤ P.n),mt u hu hu' j hj]

theorem Ordered.pre (o : Q.Ordered i) (p : Pre P Q) : P.Ordered i :=
  fun _ _ _ hi d => (o hi (d.pre p)).pre p (Nat.le_of_lt d.lt) d.le

theorem Good.pre (o : Q.Good) (p : Pre P Q) : P.Good :=
  ⟨o.ordinary.pre p,o.order.pre p⟩

theorem Good.take (o : P.Good) (i : Nat) : (P.take i).Good := o.pre (P.take_pre _)

theorem diag_good (h n : Nat) : (diag h n).Good := by
  refine ⟨diag_ordinary _ _,?_⟩
  intro r a b _ d
  have := d.pos
  have := d.lt
  have hb : b ≤ n := d.le
  have hr : r+1 ≤ h := d.row
  have e := d.eq
  rw [diag_p (by omega : a ≤ n) hr, diag_p hb hr] at e
  omega

theorem Stream.of_chain (o : P.Ordinary) (ht : b+t ≤ P.n)
    (c : Chain P 1 (b+t) b) : Stream P b t :=
  fun _ _ _ => o.inside ht c (by omega) (by omega)

theorem Stream.chain (st : Stream P b t) : Chain P 1 (b+t) b := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t = 0
    · rw [e,Nat.add_zero]
      exact .refl _
    have hp := P.lt (by omega : 0 < b+t) 1
    have hb := st t (by omega) (Nat.le_refl _)
    apply Chain.step
    have d := ih (P.p (b+t) 1-b) (by omega)
      (fun u hu hu' => st u hu (by omega))
    rw [Nat.add_sub_of_le hb] at d
    exact d

theorem Rival.shift (d : P.Rival b c) (hab : a ≤ b) (hbc : b ≤ c)
    (eq : ∀ t, 0 < t → c+t ≤ P.n → ∀ r, 0 < r →
      P.p (b+t) r = move a (b-a) (P.p (a+t) r)) :
    P.Rival a c := by
  intro t ht hct st mt s hs er
  have e : ∀ u, 0 < u → u ≤ t → ∀ j, 0 < j →
      move b (c-b) (P.p (b+u) j) = move a (c-a) (P.p (a+u) j) := by
    intro u hu hu' j hj
    rw [eq u hu (by omega) j hj,move_chain hab hbc]
  rw [← e _ ht (Nat.le_refl _) s hs]
  apply d t ht hct st _ s hs
  · intro j hj hj'
    rw [e _ ht (Nat.le_refl _) j hj, er _ hj hj']
  intro u hu hu' j hj
  rw [e _ hu (Nat.le_of_lt hu') j hj,mt _ hu hu' j hj]

end Table
end BM
