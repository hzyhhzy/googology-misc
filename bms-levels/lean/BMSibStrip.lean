import BMSibData
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}
  {f g : Nat → Nat}

theorem Safe.top (hx : x ≤ a) (hr : r ≤ h) : Safe a h r x := Safe.of_le hx hr

theorem Slot.reanchor (w : Slot P Q a s p q)
    (hb : a ≤ b) (h1 : b ≤ p) (h2 : b ≤ q) (eq : P.take b = Q.take b) :
    Slot P Q b h p q := by
  refine ⟨h1,h2,w.le,w.ge,w.len,fun v => common_initial eq v.le _,?_⟩
  intro u hu hv r hr
  rcases w.tail hu hv r hr with ⟨e,hx⟩|f
  · refine .inl ⟨e,?_⟩
    by_cases hi : r ≤ h
    · exact Safe.top (Nat.le_trans hx.le hb) hi
    rw [P.above (by omega : h < r)]
    exact .zero _ _ _
  exact .inr f

theorem Slot.cut_insert (w : Slot P Q a h p a) (hb : a ≤ b) (hp : b ≤ p) :
    ∃ U, Slot U Q a h b a ∧ Slot P U b h p b ∧ P.take b = U.take b := by
  have hz := Nat.le_trans hp w.le
  have len : (P.take b).n = b := Nat.min_eq_left hz
  have lo := take_pre_of_le P hb
  rw [w.common] at lo
  have e := insert_slot lo w.ge
  rw [len] at e
  have f := ((P.take b).insert_pre Q a).take_eq
  rw [len] at f
  exact ⟨_,e,(w.trans e.flip).reanchor hb hp (Nat.le_refl _) f.symm,f.symm⟩

theorem Slot.exact_prefix (w : Slot P Q a h p a) (eq : a = p) : P = Q := by
  subst p
  apply Table.ext (by have := w.size;omega)
  intro i _ hi r hr _
  by_cases e : i ≤ a
  · exact common_initial w.common e _
  have t := w.off (by omega : a < i) (by have := w.size;omega) hr
  simpa only [Nat.sub_self,Nat.add_zero,move_zero] using t

theorem Sibling.rebased [R : Rank h] (w : Sibling X Y t)
    (l : Slot P Q a h p a) (mp : P.Marked) (mq : Q.Marked)
    (lhs : Rebase X (P.take p) t a f) (rhs : Rebase Y (Q.take q) t a g)
    (h1 : q ≤ Q.n) (e : ∀ i, i ≤ t → f i = g i) : P ≈ʳ Q := by
  have hq : a ≤ q := Nat.le_trans rhs.target (Nat.min_le_left _ _)
  have nt : a+(q-a) = q := Nat.add_sub_of_le hq
  refine ⟨Guard.rank (W := siblingRule) (g := q-a)
    ⟨l,mp,mq,by omega,rfl,rfl,X,Y,t,f,g,?_⟩ sibling_lifts sibling_bound,
    l.back.toEmb.rank mp⟩
  rw [nt]
  refine ⟨l.insert_cut hq h1,mp.take _,mq.take _,?_,rhs,e,w⟩
  rw [take_take,Nat.min_eq_right (by omega : p ≤ p+(q-a))]
  exact lhs

/-- Repeated copies of the same detached tree up to width p. -/
structure Strip (P X : Table h) (a w k : Nat) : Prop where
  width : X.n = a+w
  copy : ∀ ⦃j⦄, j < k → Slot (P.take (a+(j+1)*w)) X a h (a+j*w) a

namespace Strip

theorem prior (d : Strip P X a m (k+1)) (eq : P.take (a+k*m) = Q.take (a+k*m)) :
    Strip Q X a m k := by
  refine ⟨d.width,?_⟩
  intro j hj
  rw [←same_pre eq (Nat.add_le_add_left (Nat.mul_le_mul_right m hj) a)]
  exact d.copy (by omega)

theorem absorb [R : Rank h] (d : Strip P X a m k) (w : Sibling X Y a)
    (slot : Slot P Q a h (a+k*m) a) (mp : P.Marked) (mq : Q.Marked)
    (pre : Pre Y Q) : P ≈ʳ Q := by
  induction k generalizing P with
  | zero =>
    rw [slot.exact_prefix (by simp)]
    exact .refl _
  | succ k ih =>
    have he : a+k*m ≤ a+(k+1)*m := by rw [Nat.succ_mul];omega
    obtain ⟨U,uq,pu,same⟩ := slot.cut_insert (by omega : a ≤ a+k*m) he
    have mu : U.Marked := uq.marked mq (by rw [←same];exact mp.take _)
    have rest := ih (d.prior same) uq mu
    have h1 := w.y.pos
    have hy := pre.le
    have hu := uq.size
    have left := (d.copy (Nat.lt_succ_self k)).back
    have right := uq.insert_cut (Nat.le_of_lt w.y.pos) hy
    rw [pre.take_eq] at right
    exact (w.rebased pu mp mu left right.back (by omega) (fun _ _ => rfl)).trans rest

end Strip
end BM.Table
