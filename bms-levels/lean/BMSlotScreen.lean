import BMSlotOrder
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Slot

theorem inner_lower (w : Slot P Q a s p q) (l : P.Live)
    (hr : p < P.root) : Slot P.lower Q.lower a s p q := by
  have small := Nat.lt_trans hr l.lt
  have hi := w.size
  have r := w.flip.live small l
  have q1 : Slot P.lower Q.lower a s p q := by
    have d := (w.flip.inner_turn small l hr).flip
    have e := d.drop (by rw [turn_n];omega)
    have g := e.keep (P.n-p)
    rw [Nat.add_sub_of_le (Nat.le_of_lt small),show q+(P.n-p) = Q.n by omega] at g
    rw [Table.lower,Table.lower,l.expand,r.expand]
    exact g
  exact q1

theorem erase (w : Slot P Q a s p q) (h : q < Q.n) (hm : 0 < m) :
    Slot (P.erase m) (Q.erase m) a s p q := by
  have he := w.size
  refine ⟨w.left,w.right,w.le,w.ge,w.len,?_,?_⟩
  · intro i r ok
    have := ok.le
    have := w.left
    have := w.right
    rw [P.erase_below (by omega : i ≤ P.n) (.inl (by omega)),
      Q.erase_below (by omega : i ≤ Q.n) (.inl (by omega)),w.fixed ok]
  intro u hu hv r hr
  rw [erase_n] at hv
  by_cases ch : q+u=Q.n ∧ m ≤ r
  · rw [show p+u=P.n by omega,ch.1,P.erase_above hm ch.2,Q.erase_above hm ch.2]
    exact .fixed (.zero _ _ _)
  rw [P.erase_below (by omega : p+u ≤ P.n) (by omega),Q.erase_below hv (by omega)]
  exact w.tail hu hv r hr

theorem boundary (w : Slot P Q a s p q) (hi : 0 < i) (nt : q < Q.n)
    (b : Boundary P (p+i)) : Boundary Q (q+i) := by
  have he := w.size
  rcases b with ⟨l,h,o⟩|⟨r,hr,hp,h,o⟩
  · have r := w.flip.live (by omega) l
    exact .inl ⟨r,((w.roots nt r).offset w hi).mp h,(w.inner_lower l (by omega)).ordered hi o⟩
  have f := w.last nt hr
  exact .inr ⟨r,hr,f.pos.mp hp,Nat.lt_of_not_ge fun e =>
    Nat.not_le_of_lt h ((f.offset w hi).mpr e),(w.erase nt hr).ordered hi o⟩

theorem screen (w : Slot P Q a s p q) (hi : 0 < i) (hv : q+v ≤ Q.n)
    (b : Screen P (p+i) (p+v)) : Screen Q (q+i) (q+v) := by
  intro h
  have z := w.keep v
  have nt : q < (Q.take (q+v)).n := by rw [take_n];omega
  obtain ⟨pre,tip⟩ := b (by omega)
  exact ⟨(z.drop nt).ordered hi pre,z.boundary hi nt tip⟩


theorem region (w : Slot P Q a s p q) (hi : 0 < i) (d : Region P (p+i) (p+v)) :
    Region Q (q+i) (q+v) := by
  have lim := d.base
  have hu := d.le
  have n := w.size
  refine ⟨by omega,by omega,w.flip.path hu (by omega) (.inner (by omega)) (.inner hi) d.path,?_⟩
  intro x y hx h' hy hy' c
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ x by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ y by omega)
  exact d.stop (by omega : p+v < p+u) (by omega) (by omega : p+i < p+t) (by omega)
    (w.path h' (by omega) (.inner (by omega)) (.inner (by omega)) c)

theorem cap (w : Slot P Q a s p q) (hi : 0 < i) (d : Capped P (p+i) t (p+v)) :
    Capped Q (q+i) t (q+v) := by
  intro x r hx hv hr eq
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ x by omega)
  have l := w.tail (by omega : 0 < u) hv r (by omega)
  rw [eq] at l
  exact d (by omega : p+v < p+u) (by have := w.size;omega) hr
    (l.unique (Link.inner (r := r) hi) w.left w.right)

theorem leaf (w : Slot P Q a s p q) (hi : 0 < i) (d : Leaf P (p+i)) : Leaf Q (q+i) := by
  intro x hx hv c
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ x by omega)
  exact d (by omega : p+i < p+u) (by have := w.size;omega)
    (w.path hv (by omega) (.inner (by omega)) (.inner hi) c)

end Slot
end BM.Table
