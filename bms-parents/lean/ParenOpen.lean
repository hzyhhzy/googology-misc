import BMConvert

/-!
A rule that does not require ancestry. An external address in a copy
stays fixed. After the first turn such a row can be inherited instead
of being read from the controller. This includes a gap in the rows.
-/
namespace BM.Table.Parents
set_option autoImplicit false
variable {h k i j r s : Nat} {P Q : Table h}

/-- The controller moves with the copy. Its old root is now the
first seam column. -/
def restart (P : Table h) (s : Nat) := P.turn.weaken s P.n

theorem sameTerms (lp : P.Live) (lq : Q.Live) (size : Q.n = P.n)
    (root : Q.root = P.root) (limit : Q.top ≤ P.top)
    (old : ∀ i, i < P.n → ∀ r, Q.p i r = P.p i r)
    (low : ∀ r, r < Q.top → Q.p Q.n r = P.p P.n r)
    (ext : ∀ r, Q.top ≤ r → r < P.top →
      P.p P.n r = P.p P.root r) (k : Nat) :
    Q.expand k = P.expand k := by
  have w : Q.w = P.w := by rw [Table.w,Table.w,root,size]
  have n : (Q.expand k).n = (P.expand k).n := by
    rw [lq.expand_n,lp.expand_n,w,size]
  apply Table.ext n
  intro i hi hi' r hr _
  by_cases a : i < P.n
  · rw [expand_old (by omega : i < Q.n), expand_old a,old i a]
  obtain ⟨j,x,hj,hl,hx,rfl⟩ := lp.block (by have := lp.lt; omega : P.root ≤ i)
    (Nat.le_trans hi' (Nat.le_of_eq n))
  rcases Nat.eq_or_lt_of_le hl with e|ht
  · subst x
    have hh : P.root+j*P.w = Q.root+j*Q.w := by rw [root,w]
    by_cases high : P.top ≤ r
    · rw [lp.expand_head hj high,hh,lq.expand_head hj (Nat.le_trans limit high),
        root,old P.root lp.lt]
    obtain _|j := j
    · simp at a;omega
    rw [lp.expand_link hj (by omega : r < P.top),hh]
    by_cases lo : r < Q.top
    · rw [lq.expand_link hj lo,w,root,low r lo]
    rw [lq.expand_head hj (by omega : Q.top ≤ r),root,old P.root lp.lt,
      ext r (by omega) (by omega),move_lt (P.lt lp.pos r)]
  rw [lp.expand_copy ht hx hj,←w,lq.expand_copy (by omega : Q.root < x)
    (by omega) hj,root,old x hx]

theorem restart_terms (lp : P.Live) (hs : 0 < s) (hs' : s ≤ P.top)
    (he : ∀ r, s ≤ r → r < P.top → P.p P.n r < P.root) (k : Nat) :
    (restart P s).expand k = P.expand (k+1) := by
  have hst := Nat.le_trans hs' P.top_le
  have e : P.n < P.turn.n := by rw [turn_n];have := lp.wpos;omega
  have t := weaken_top e lp.npos hs hst
  have b := weaken_root e lp.npos hs hst
  have l : (P.turn.weaken s P.n).Live := by rw [Live,t];exact hs
  rw [restart,Nat.add_comm k 1,←lp.expand_add 1]
  change _ = P.turn.expand k
  apply sameTerms lp.turn l rfl (b.trans lp.turn_root.symm)
    (by rw [t,lp.turn_top];exact hs')
  · intro i hi r
    exact P.turn.weaken_fixed _ (Nat.le_of_lt hi) (.inl hi)
  · intro r hr
    rw [t] at hr
    exact P.turn.weaken_low _ hr
  intro r hr hr'
  rw [t] at hr
  rw [lp.turn_top] at hr'
  rw [turn_n,lp.turn_copy lp.lt (Nat.le_refl _),lp.turn_root,lp.turn_seam,
    seam,if_pos hr',move_lt (he r hr hr')]

variable [R : Rank h]

theorem cofinal_eq (lp : P.Live) (lq : Q.Live)
    (e : ∀ k, Q.expand k = P.expand (k+1)) : P ≈ʳ Q := by
  constructor
  · apply Weak.of_terms
    intro k _
    apply (P.expand_desc_expand (Nat.le_succ k)).weak.thenBelow
    rw [←e]
    exact expand_below lq.npos _
  apply Weak.of_terms
  intro k _
  rw [e]
  exact expand_below lp.npos _

theorem restart_equal (lp : P.Live) (hs : 0 < s) (hs' : s ≤ P.top)
    (he : ∀ r, s ≤ r → r < P.top → P.p P.n r < P.root) :
    P ≈ʳ restart P s := by
  have e : P.n < P.turn.n := by rw [turn_n];have := lp.wpos;omega
  apply cofinal_eq lp _ (restart_terms lp hs hs' he)
  rw [Live,restart,weaken_top e lp.npos hs (Nat.le_trans hs' P.top_le)]
  exact hs

end BM.Table.Parents
