import BMCross
/-!
Every diagonal descendant passes every intrinsic comparison.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s : Nat} {P Q : Table h}

theorem Ordinary.cross (o : P.Ordinary)
    (ok : P.Pair r a P.n → P.InOrder r a P.n) (hl : P.Live) (hij : i < j) (hj : j ≤ k)
    (ha : P.root < a) (ha' : a < P.n) (hb : P.root ≤ b) (hb' : b < P.n)
    (e : (P.expand k).Pair r (a+i*P.w) (b+j*P.w)) :
    (P.expand k).InOrder r (a+i*P.w) (b+j*P.w) := by
  have hm := o.marked
  obtain ⟨c,_,hr⟩ := hl.across hm hij hj (Nat.le_of_lt ha) ha' hb hb' e.path
  have cw : Chain P (r+1) P.n P.root := .step (hl.root_chain hm hr)
  have cy := o.interval (Nat.le_refl _) cw c (Nat.le_of_lt ha)
  have pr := (cy.next (Nat.ne_of_gt ha)).le
  have ef := e.eq
  rw [hl.expand_copy ha ha' (by omega : i ≤ k),move_ge pr] at ef
  have l := P.lt (by omega : 0 < a) (r+1)
  have eij := hl.block_lt ha' (Nat.le_refl _) hij
  rcases hl.far hm hij hj hb hb' (r+1) with ofar|⟨eb,hr',_⟩
  · omega
  subst b
  obtain _|l' := j
  · omega
  have := hl.head_low hm hj hr'
  have eq : i = l' := by
    by_cases il : i < l'
    · have := hl.block_lt ha' (Nat.le_refl _) il
      omega
    omega
  subst l'
  rw [hl.head_succ] at e ⊢
  exact seam_order_of ok hl hj ha ha' c hr' e

theorem Good.cross (o : P.Good) (hl : P.Live) (hij : i < j) (hj : j ≤ k)
    (ha : P.root < a) (ha' : a < P.n) (hb : P.root ≤ b) (hb' : b < P.n)
    (e : (P.expand k).Pair r (a+i*P.w) (b+j*P.w)) :
    (P.expand k).InOrder r (a+i*P.w) (b+j*P.w) :=
  o.ordinary.cross (o.order (Nat.zero_le _)) hl hij hj ha ha' hb hb' e

theorem Good.unrolled (o : P.Good) (hl : P.Live) (k : Nat) :
    (P.expand k).Good := by
  refine ⟨o.ordinary.expand _,?_⟩
  intro r x y _ e
  by_cases hy : y < P.n
  · exact o.first hl hy e
  have root := hl.lt
  obtain ⟨j,b,hj,hb,hb',rfl⟩ := hl.block (by omega : P.root ≤ y) e.le
  by_cases hx : x < P.root
  · rw [← move_lt hx (j*P.w)] at e ⊢
    exact o.aligned ⟨hl,by omega,hb',hj,.inl hb⟩ e
  have hxy := e.lt
  obtain ⟨i,a,_,ha,ha',rfl⟩ := hl.block (by omega : P.root ≤ x)
    (Nat.le_trans (Nat.le_of_lt hxy) e.le)
  have ie := hl.index_le ha hb' (Nat.le_of_lt hxy)
  rcases Nat.eq_or_lt_of_le ie with eq|lt
  · subst j
    exact o.same hl hj ha (by omega) hb' e
  rcases Nat.eq_or_lt_of_le ha with eq|ha
  · subst a
    exact o.head_later hl lt hj hb hb' e
  exact o.cross hl lt hj ha ha' hb hb' e

theorem Good.expand (o : P.Good) (k : Nat) : (P.expand k).Good := by
  by_cases hl : P.Live
  · exact o.unrolled hl _
  rw [inert hl]
  exact o.take _

theorem Good.desc (o : P.Good) (d : Desc P Q) : Q.Good := by
  induction d with
  | refl => exact o
  | cons s _ ih =>
    obtain ⟨_,k,rfl⟩ := s
    exact ih (o.expand _)

theorem Standard.good (st : P.Standard) : P.Good := by
  obtain ⟨n,d⟩ := st
  exact (diag_good h n).desc d

end BM.Table
