import BMSlot
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z : Nat} {P Q U V : Table h}

theorem Marked.first_ok (hm : P.Marked) (hx : x ≤ P.n) (hr : 0 < r) :
    P.p x r ≤ P.p x 1 := hm.row_le hx hr

namespace Slot

theorem drop (d : Slot P Q a s p q) (h : q < Q.n) : Slot P.drop Q.drop a s p q := by
  have f := d.keep (Q.n-q-1)
  have := d.size
  rw [show p+(Q.n-q-1) = P.n-1 by omega,show q+(Q.n-q-1) = Q.n-1 by omega] at f
  exact f

theorem last (d : Slot P Q a s p q) (h : q < Q.n) (hr : 0 < r) :
    Link a s p q r (P.p P.n r) (Q.p Q.n r) := by
  have := d.size
  have e := d.tail (by omega : 0 < Q.n-q) (by omega) r hr
  rw [show p+(Q.n-q) = P.n by omega,show q+(Q.n-q) = Q.n by omega] at e
  exact e

theorem top (d : Slot P Q a s p q) (h : q < Q.n) : P.top = Q.top := by
  apply P.control_unique
  · by_cases ht : Q.top = 0
    · exact .inl ht
    have hu : 0 < Q.top := Nat.pos_of_ne_zero ht
    exact .inr (Nat.ne_of_gt ((d.last h hu).pos.mpr (Nat.pos_of_ne_zero (Q.at_control ht))))
  intro r hr
  have e := (d.last h (by omega : 0 < r)).pos
  rw [top_zero hr] at e
  omega

theorem live (d : Slot P Q a s p q) (h : q < Q.n) (hl : Q.Live) : P.Live := by
  unfold Live
  rw [d.top h]
  exact hl

theorem roots (d : Slot P Q a s p q) (h : q < Q.n) (hl : Q.Live) :
    Link a s p q Q.top P.root Q.root := by
  rw [(d.live h hl).root_eq,hl.root_eq,d.top h]
  exact d.last h hl

theorem tail_start (d : Slot P Q a s p q) (hg : Q.Ordinary)
    (bridge : Chain P (s+1) a (Q.p a (s+1)))
    (hu : 0 < v) (hv : q+v ≤ Q.n) (hr : 0 < r) :
    Chain P (r+1) (P.p (p+v) r) (P.p (p+v) (r+1)) := by
  have lo := d.tail hu hv r hr
  have hi := d.tail hu hv (r+1) (by omega)
  have c := hg _ hv r
  by_cases fit : Link a s p q (r+1) (P.p (p+v) r) (Q.p (q+v) r)
  · exact d.path (Nat.le_trans (Q.le _ _) hv) (by omega) fit hi c
  have e : P.p (p+v) r = a ∧ Q.p (q+v) r = a ∧ r = s ∧ 0 < a := by
    rcases lo with ⟨eq,sa⟩|f
    · have : ¬Safe a s (r+1) (P.p (p+v) r) := fun t => fit (.inl ⟨eq,t⟩)
      unfold Safe at *
      omega
    exact False.elim (fit (.inr f))
  obtain ⟨e1,e2,rfl,ha⟩ := e
  rw [e1]
  rw [e2] at c
  have hz := hi.symm.same (Nat.le_trans c.le d.right)
  have hlt : Q.p (q+v) (r+1) < a := by
    have := hz.2
    unfold Safe at this
    omega
  apply bridge.trans
  rw [← hz.1]
  exact (c.next (Nat.ne_of_gt hlt)).same fun i _ h =>
    d.fixed (.inl (Nat.lt_of_le_of_lt h (Q.lt ha _)))

theorem ordinary (d : Slot P Q a s p q) (hg : Q.Ordinary)
    (hp : (P.take p).Ordinary)
    (start : p < P.n → Chain P 1 p (P.p (p+1) 1))
    (bridge : Chain P (s+1) a (Q.p a (s+1))) : P.Ordinary := by
  intro i hi r
  by_cases e : i ≤ p
  · rw [← P.take_p e,← P.take_p e]
    exact (hp i (by rw [take_n]; omega) r).pre (P.take_pre _) (by
      rw [take_n];have := (P.take p).le i r;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
  have := d.size
  have hu : 0 < u := by omega
  have hv : q+u ≤ Q.n := by omega
  by_cases hr : r = 0
  · subst r
    by_cases hu1 : u = 1
    · subst u; rw [P.base, Nat.add_sub_cancel];exact start (by omega)
    apply d.path (Nat.le_trans (Q.le _ 0) hv) (by omega : 0 < 0+1) _
      (d.tail hu hv (0+1) (by omega)) (hg _ hv 0)
    rw [P.base,Q.base]
    exact .inr ⟨u-1,by omega,by omega,by omega⟩
  exact d.tail_start hg bridge hu hv (by omega)

end Slot
end BM.Table
