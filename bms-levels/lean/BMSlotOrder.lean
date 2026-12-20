import BMBook
/-! Local lexicographic checks are invariant under a change to a
detached prefix. The relative displacement of the compared addresses
is unchanged. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Link.relative (e : Link a s p q r x y) (lp : a ≤ p) (lq : a ≤ q)
    (hu : 0 < u) (v : Nat) :
    Link a s p q r (move (p+u) (p+v-(p+u)) x) (move (q+u) (q+v-(q+u)) y) := by
  rcases e with ⟨eq,sa⟩ | ⟨t,ht,rfl,rfl⟩
  · have := sa.le
    rw [move_lt (by omega : x < p+u),move_lt (by omega : y < q+u),←eq]
    exact .fixed sa
  rcases Nat.lt_or_ge t u with lt|ge
  · rw [move_lt (by omega : p+t < p+u),move_lt (by omega : q+t < q+u)]
    exact .inner ht
  rw [move_ge (by omega : p+u ≤ p+t),move_ge (by omega : q+u ≤ q+t)]
  exact .inr ⟨t+(v-u),by omega,by omega,by omega⟩

theorem Link.offset (e : Link a s p q r x y) (mv : Slot P Q a s p q)
    (hu : 0 < u) : p+u ≤ x ↔ q+u ≤ y :=
  (Link.inner (r := r) hu).mono e mv.left mv.right

namespace Slot

theorem add (w : Slot P Q a s p q) (hu : 0 < u) (hv : q+u+t ≤ Q.n)
    (hr : 0 < r) : Link a s p q r (P.p (p+u+t) r) (Q.p (q+u+t) r) := by
  rw [Nat.add_assoc,Nat.add_assoc]
  rw [Nat.add_assoc] at hv
  exact w.tail (by omega) hv r hr

theorem stream (w : Slot P Q a s p q) (hu : 0 < u) (hv : q+u+t ≤ Q.n)
    (st : Stream Q (q+u) t) : Stream P (p+u) t :=
  fun k hk ht => ((w.add hu (by omega : q+u+k ≤ Q.n) (by omega : 0 < 1)).offset w hu).mpr
    (st k hk ht)

theorem match_row (w : Slot P Q a s p q) (hu : 0 < u) (lt : u < v)
    (hv : q+v+t ≤ Q.n) (hr : 0 < r)
    (e : Q.p (q+v+t) r = move (q+u) (q+v-(q+u)) (Q.p (q+u+t) r)) :
    P.p (p+v+t) r = move (p+u) (p+v-(p+u)) (P.p (p+u+t) r) := by
  have b := w.add (by omega : 0 < v) hv hr
  rw [e] at b
  exact b.unique ((w.add hu (by omega : q+u+t ≤ Q.n) hr).relative w.left w.right hu v)
    w.left w.right


theorem rival (w : Slot P Q a s p q) (hu : 0 < u) (lt : u < v)
    (o : Rival P (p+u) (p+v)) : Rival Q (q+u) (q+v) := by
  intro t ht hv st mt r hr pre
  have l := w.add (by omega : 0 < v) hv hr
  have f := (w.add hu (by omega : q+u+t ≤ Q.n) hr).relative w.left w.right hu v
  apply (l.mono f w.left w.right).mp
  apply o t ht (by have := w.size;omega) (w.stream (by omega) hv st) _ r hr
  · exact fun _ h h' => w.match_row hu lt hv h (pre _ h h')
  intro k hk hk' j hj
  exact w.match_row hu lt (by omega : q+v+k ≤ Q.n) hj (mt _ hk hk' _ hj)

theorem lead (w : Slot P Q a s p q) (hu : 0 < u) (lt : u < v)
    (hv : q+v ≤ Q.n) (o : Lead P r (p+u) (p+v)) :
    Lead Q r (q+u) (q+v) := by
  intro j hj pre
  apply ((w.tail (by omega : 0 < v) hv j (by omega)).mono
    (w.tail hu (by omega) j (by omega)) w.left w.right).mp
  apply o _ hj
  intro k hk hk'
  have l := w.tail (by omega : 0 < v) hv k (by omega)
  rw [pre k hk hk'] at l
  exact l.unique (w.tail hu (by omega) k (by omega)) w.left w.right

theorem pair (w : Slot P Q a s p q) (hu : 0 < u)
    (z : Pair Q r (q+u) (q+v)) : Pair P r (p+u) (p+v) := by
  have lt := z.lt
  have hv := z.le
  have hi : 0 < v := by omega
  refine ⟨z.row,by omega,by omega,by have := w.size;omega,?_,?_⟩
  · by_cases e : r=0
    · rw [e];exact .base _ (by omega)
    exact w.path hv (by omega) (.inner hi) (.inner hu) z.path
  have b := w.tail hu (by omega) (r+1) (by omega)
  rw [z.eq] at b
  exact b.unique (w.tail hi hv _ (by omega)) w.left w.right

theorem ordered (w : Slot P Q a s p q) (hi : 0 < i) (ord : Ordered P (p+i)) :
    Ordered Q (q+i) := by
  intro r x y hx z
  have hy := z.lt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ x by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ y by omega)
  have hv := z.le
  have o := ord (by omega) (w.pair (by omega) z)
  refine ⟨w.lead (by omega) (by omega) hv o.lead,?_⟩
  intro tie
  apply w.rival (by omega) (by omega)
  apply o.next
  intro k hk
  have l := w.tail (by omega : 0 < v) hv k (by omega)
  rw [tie _ hk] at l
  exact l.unique (w.tail (by omega : 0 < u) (by omega) _ (by omega)) w.left w.right

end Slot
end BM.Table
