import BMShieldRank
/-! A single protected-pair condition works both for dense and sparse
preparation. A checked endpoint and a covered leaf require no extra
assumption on the lower part of the earlier column. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


def Leaf (P : Table h) (y : Nat) : Prop :=
  ∀ ⦃z⦄, y < z → z ≤ P.n → ¬Chain P 1 z y

theorem Leaf.next (w : Leaf P y) (hy : y < P.n) : P.p (y+1) 1 < y := by
  by_cases e : P.p (y+1) 1 < y
  · exact e
  have := P.lt (by omega : 0 < y+1) 1
  exact False.elim (w (Nat.lt_succ_self _) hy (.step (by
    rw [show P.p (y+1) 1=y by omega];exact .refl _)))

theorem Ordinary.leaf (o : P.Ordinary) (h : y < P.n → P.p (y+1) 1 < y) : Leaf P y := by
  intro z hy hz c
  have := o.inside hz c (by omega : y < y+1) hy
  have := h (by omega)
  omega

theorem Terminal.leaf (w : Terminal P i y s) (c : Chain P 1 y i) : Leaf P y :=
  fun _ h h' f => w.last h h' (f.trans c)

theorem Region.leaf (w : Region P i y) (e : i < y) : Leaf P y :=
  fun _ h h' => w.stop h h' e (Nat.le_refl _)

theorem Leaf.ok (w : Leaf P y) (lead : Lead P r i y) : InOrder P r i y := by
  refine ⟨lead,?_⟩
  intro _ t ht hv stream
  exact False.elim (w (by omega : y < y+t) hv stream.chain)

theorem Pair.lead (w : Pair P r i y) (e : P.control y ≤ r+1) :
    Lead P r i y := by
  intro j hj _
  by_cases h : j = r+1
  · rw [h,w.eq];omega
  rw [P.above_control (by omega : P.control y < j)]
  omega

theorem Marked.ctrl_le (mp : P.Marked) (hy : y ≤ P.n) (hr : 0 < r)
    (e : P.p y r = 0) : P.control y < r := by
  by_cases hi : r ≤ P.control y
  · have := mp.row_le hy hi
    have := P.at_control (by omega : P.control y ≠ 0)
    omega
  omega


def Covered (P : Table h) (f : Nat → Nat) (r i y : Nat) : Prop :=
  P.p y (r+1) = 0 ∧ ∃ k, i ≤ k ∧ k ≤ P.p y r ∧ y ≤ f k

def Protected (P : Table h) (f : Nat → Nat) (r i y : Nat) : Prop :=
  Leaf P y ∧ (Terminal P i y (r+1) ∨ (f i = y ∧ Lead P r i y) ∨ Covered P f r i y)

theorem Protected.lead (w : Protected P f r i y) (mp : P.Marked) (p : Pair P r i y) :
    Lead P r i y := by
  rcases w.2 with t|z|c
  · exact p.lead (Nat.le_of_eq t.control)
  · exact z.2
  exact p.lead (Nat.le_of_lt (mp.ctrl_le p.le (Nat.succ_pos _) c.1))

theorem Protected.ok (w : Protected P f r i y) (mp : P.Marked) (p : Pair P r i y) :
    InOrder P r i y := w.1.ok (w.lead mp p)

theorem Protected.terminal (t : Terminal P i y (r+1)) (c : Chain P 1 y i) :
    Protected P f r i y := ⟨t.leaf c,.inl t⟩

theorem Protected.endpoint (reg : Region P i (f i)) (eq : f i = y)
    (e : i < y) (lead : Lead P r i y) : Protected P f r i y :=
  ⟨Region.leaf (eq ▸ reg) e,.inr (.inl ⟨eq,lead⟩)⟩

end BM.Table
