import BMSibCopies
/-!
An executable splice keeps the suffix after p. Internal parents in
that suffix are translated by its new starting position. Outside
parents retain their absolute addresses.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}

structure Detached (P : Table h) (a s p : Nat) : Prop where
  base : a ≤ p
  le : p ≤ P.n
  safe : ∀ ⦃i r⦄, p < i → i ≤ P.n → 0 < r → P.p i r ≤ p → Safe a s r (P.p i r)

theorem Detached.start (w : Detached P a s p) (e : p < P.n) :
    P.p (p+1) 1 ≤ a :=
  (w.safe (Nat.lt_succ_self _) e (Nat.succ_pos _)
    (Nat.le_of_lt_succ (P.lt (Nat.succ_pos _) _))).le

theorem Slot.detached (l : Slot P Q a s p q) : Detached P a s p := by
  refine ⟨l.left,l.le,?_⟩
  intro i r hi hi' hr hy
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
  exact ((l.tail (by omega : 0 < v) (by have := l.size;omega) r hr).same hy).2

theorem Ordinary.no_entry (o : P.Ordinary) (hi : p < i) (hi' : i ≤ P.n)
    (hr : 0 < r) (hy : P.p i r ≤ p) : P.p i r ≤ P.p (p+1) 1 :=
  o.inside hi' (o.marked.first hi' hr) (Nat.lt_succ_of_le hy) hi

theorem Ordinary.detached (o : P.Ordinary) (ha : a ≤ p) (hp : p ≤ P.n)
    (hx : p < P.n → P.p (p+1) 1 ≤ a) : Detached P a h p := by
  refine ⟨ha,hp,?_⟩
  intro i r hi hi' hr hy
  by_cases hh : r ≤ h
  · exact .of_le (Nat.le_trans (o.no_entry hi hi' hr hy) (hx (by omega))) hh
  rw [P.above (by omega : h < r)]
  exact .zero _ _ _

def relocate (p q y : Nat) := if y ≤ p then y else q+(y-p)

def stitch (P Q : Table h) (p : Nat) := build h (Q.n+(P.n-p)) fun i r =>
  if i ≤ Q.n then Q.p i r
  else relocate p Q.n (P.p (p+(i-Q.n)) r)

@[simp] theorem stitch_n (P Q : Table h) (p : Nat) :
    (P.stitch Q p).n = Q.n+(P.n-p) := rfl

theorem stitch_pre (P Q : Table h) (p : Nat) : Pre Q (P.stitch Q p) := by
  refine ⟨by rw [stitch_n];omega,?_⟩
  intro i hi r
  by_cases hr : r = 0
  · simp [hr]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  unfold stitch
  rw [build_p (by omega) (by omega) (by omega)]
  · rw [if_pos hi]
  rw [if_pos hi];exact Q.lt (by omega) _

theorem Detached.row (w : Detached P a s p) (ha : a ≤ Q.n)
    (hu : 0 < u) (hv : p+u ≤ P.n) (hr : 0 < r) :
    (P.stitch Q p).p (Q.n+u) r = relocate p Q.n (P.p (p+u) r) := by
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
    simp [relocate]
  have e : relocate p Q.n (P.p (p+u) r) < Q.n+u := by
    unfold relocate
    split
    · rename_i hy
      have := (w.safe (by omega : p < p+u) hv hr hy).le
      omega
    have := P.lt (by omega : 0 < p+u) r;omega
  unfold stitch
  rw [build_p (by omega) hr (by omega)]
  · rw [if_neg (by omega : ¬Q.n+u ≤ Q.n),Nat.add_sub_cancel_left]
  rw [if_neg (by omega : ¬Q.n+u ≤ Q.n),Nat.add_sub_cancel_left]
  exact e

theorem Detached.slot (w : Detached P a s p) (ha : a ≤ Q.n)
    (same : ∀ ⦃x r⦄, Safe a s r x → Q.p x r = P.p x r) :
    Slot P (P.stitch Q p) a s p Q.n := by
  have h1 := w.le
  refine ⟨w.base,ha,h1,by rw [stitch_n];omega,by rw [stitch_n];omega,?_,?_⟩
  · intro x r e
    rw [←same e,(P.stitch_pre Q p).eq (Nat.le_trans e.le ha)]
  intro u hu hv r hr
  rw [stitch_n] at hv
  rw [w.row ha hu (by omega) hr,relocate]
  split
  · rename_i hy
    exact .fixed (w.safe (by omega) (by omega) hr hy)
  exact .inr ⟨P.p (p+u) r-p,by omega,by omega,rfl⟩

theorem Slot.reloc (w : Slot P Q a s p q) (hu : 0 < u) (hv : q+u ≤ Q.n) (hr : 0 < r) :
    Q.p (q+u) r = relocate p q (P.p (p+u) r) := by
  unfold relocate
  rcases w.tail hu hv r hr with ⟨e,sa⟩|⟨v,hv,h1,h2⟩
  · rw [if_pos (Nat.le_trans sa.le w.left),e]
  rw [h1,h2,if_neg (by omega : ¬p+v ≤ p),Nat.add_sub_cancel_left]

theorem Slot.uniqueness (l : Slot P Q a s p q) (f : Slot P A b t p q)
    (e : Q.take q = A.take q) : Q = A := by
  have := l.size
  have := f.size
  apply Table.ext (by omega)
  intro i _ hi r hr _
  by_cases hv : i ≤ q
  · exact common_initial e hv _
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ i by omega)
  rw [l.reloc (by omega) hi hr,f.reloc (by omega : 0 < v) (by omega) hr]

end BM.Table
