import BMSibStrip
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}

theorem Slot.from_off (ha : a ≤ Q.n) (hn : P.n = Q.n+d)
    (same : ∀ i, i ≤ a → ∀ r, P.p i r = Q.p i r)
    (offset : ∀ i, a < i → i ≤ Q.n → ∀ r, 0 < r →
      P.p (i+d) r = move (a+1) d (Q.p i r)) : Slot P Q a h (a+d) a := by
  refine ⟨by omega,Nat.le_refl _,by omega,ha,by omega,fun e => same _ e.le _,?_⟩
  intro u hu hv r hr
  rw [show a+d+u=a+u+d by omega,offset _ (by omega) hv _ hr]
  by_cases hy : Q.p (a+u) r ≤ a
  · rw [move_lt (by omega : Q.p (a+u) r < a+1)]
    apply Link.fixed
    by_cases h1 : r ≤ h
    · exact .of_le hy h1
    rw [Q.above (by omega : h < r)];exact .zero _ _ _
  rw [move_ge (by omega : a+1 ≤ Q.p (a+u) r)]
  exact .inr ⟨Q.p (a+u) r-a,by omega,by omega,by omega⟩

theorem Stage.strip (w : Stage P C G d) (hs : G.top = 1)
    (sub : Pre P X) : Strip X G.drop (G.root-1) G.w d := by
  have h1 := w.live.pos
  have h2 := w.live.root_w
  have ha := w.live.lt
  have h3 : G.root-1+1 = G.root := by omega
  have hn := w.n
  have hv := w.left
  have hp := sub.le
  refine ⟨by rw [drop_n];omega,?_⟩
  intro j hj
  have len := Nat.mul_le_mul_right G.w hj
  change (j+1)*G.w ≤ _ at len
  have lx : G.root-1+(j+1)*G.w ≤ X.n := by omega
  apply Slot.from_off (by rw [drop_n];omega)
  · rw [take_n,Nat.min_eq_left lx,drop_n,Nat.succ_mul];omega
  · intro i hi r
    rw [X.take_p (by omega : i ≤ G.root-1+(j+1)*G.w),←sub.eq (by omega : i ≤ P.n),
      w.prior (by omega : i < G.n),drop_p (by omega : i < G.n)]
  intro i hi hi' r hr
  rw [drop_n] at hi'
  rw [Nat.succ_mul] at len
  have he : i+j*G.w < P.n := by omega
  rw [X.take_p (by rw [Nat.succ_mul];omega : i+j*G.w ≤ G.root-1+(j+1)*G.w),
    ←sub.eq (Nat.le_of_lt he),w.prev he,w.live.pump_old (by omega : i < G.n)
      (Nat.le_of_lt hj),h3,drop_p (by omega : i < G.n)]
  by_cases h0 : i=G.root
  · subst i
    rw [w.live.pump_head j r (by omega),move_lt (G.lt h1 _)]
  rw [w.live.pump_copy (by omega : G.root < i) (by omega)]

theorem Stage.detach_sibling (w : Stage P C G d) (hs : G.top = 1) :
    Slot P (P.quotient G d) (G.root-1) h (G.root-1+d*G.w) (G.root-1) := by
  have hp := w.live.pos
  have hq := w.extent.1
  have hv := w.left
  have hn := w.n
  apply Slot.from_off (by omega) (by rw [w.width];omega)
  · intro i hi r
    exact (w.past (by omega) _).symm
  intro i hi hi' r hr
  rw [Nat.sub_add_cancel hp]
  exact w.sibling_edge hs (by omega) hi' hr

end BM.Table
