import BMTransfer
/-!
For two columns in a single copy the ancestor test reflects back to the
source. An ancestor path which crosses two copies factors through the
controller of the earlier one.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s : Nat} {P Q : Table h}

theorem Live.pull (hl : P.Live) (hm : P.Marked) (hi : i ≤ k) (hb : b < P.n)
    (c : Chain (P.expand k) r (move P.root (i*P.w) b) (move P.root (i*P.w) a)) :
    Chain P r b a := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have hab := move_le_iff.mp c.le
    rcases Nat.eq_or_lt_of_le hab with hab | hab
    · subst b; exact .refl _
    have hb' := P.lt (by omega : 0 < b) r
    by_cases e : b < P.root
    · rw [move_lt e,move_lt (by omega : a < P.root)] at c
      exact c.same fun _ _ hu => (expand_old (Nat.lt_of_le_of_lt hu hb) _ _).symm
    have cn := c.next (Nat.ne_of_gt (move_mono hab))
    rw [move_ge (by omega : P.root ≤ b)] at cn
    rcases Nat.eq_or_lt_of_le (show P.root ≤ b by omega) with u | u
    · subst b
      rw [move_lt hab] at c cn
      rw [move_self] at c
      by_cases hr : r < P.top
      · have d := c.squeeze (hl.expand_ret hm hr hi) (Nat.le_of_lt hab)
        exact d.same fun _ _ hu => (expand_old (Nat.lt_of_le_of_lt hu hb) _ _).symm
      rw [hl.expand_head hi (by omega : P.top ≤ r)] at cn
      exact .step (cn.same fun _ _ hu =>
        (expand_old (Nat.lt_of_le_of_lt hu (Nat.lt_trans hb' hb)) _ _).symm)
    rw [hl.expand_copy u hb hi] at cn
    exact .step (ih _ hb' (Nat.lt_trans hb' hb) cn)

theorem Live.via_head (hl : P.Live) (hj : j ≤ k) (hy : P.root ≤ y)
    (hy' : y < P.root+j*P.w) (hb : P.root ≤ b) (hb' : b < P.n)
    (c : Chain (P.expand k) r (b+j*P.w) y) :
    Chain (P.expand k) r (b+j*P.w) (P.root+j*P.w) ∧
    Chain (P.expand k) r (P.root+j*P.w) y ∧ r < P.top := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have cn := c.next (by omega)
    rcases Nat.eq_or_lt_of_le hb with h | h
    · subst b
      refine ⟨.refl _,c,?_⟩
      by_cases hr : r < P.top
      · exact hr
      rw [hl.expand_head hj (by omega : P.top ≤ r)] at cn
      have := cn.le
      have := P.lt hl.pos r
      omega
    rw [hl.expand_copy h hb' hj] at cn
    have e : P.root ≤ P.p b r := by
      by_cases d : P.p b r < P.root
      · rw [move_lt d] at cn
        have := cn.le
        omega
      omega
    rw [move_ge e] at cn
    have l := P.lt (by omega : 0 < b) r
    obtain ⟨d,g,f⟩ := ih _ l e (by omega) cn
    refine ⟨.step ?_,g,f⟩
    rw [hl.expand_copy h hb' hj,move_ge e]
    exact d

theorem Live.across (hl : P.Live) (hm : P.Marked)
    (hij : i < j) (hj : j ≤ k) (ha : P.root ≤ a) (ha' : a < P.n)
    (hb : P.root ≤ b) (hb' : b < P.n)
    (c : Chain (P.expand k) r (b+j*P.w) (a+i*P.w)) :
    Chain P r P.n a ∧ Chain P r b P.root ∧ r < P.top := by
  obtain ⟨ca,cb,hr⟩ := hl.via_head hj (by omega : P.root ≤ a+i*P.w)
    (hl.block_lt ha' (Nat.le_refl _) hij) hb hb' c
  refine ⟨.step ?_,hl.pull hm hj hb' (by rw [move_ge hb,move_self]; exact ca),hr⟩
  have u := hl.block_lt ha' (Nat.le_refl _) (Nat.lt_succ_self i)
  have d := cb.squeeze (hl.head_path hm hr hij hj) (Nat.le_of_lt u)
  have e := d.next (Nat.ne_of_gt u)
  rw [hl.expand_link (by omega : i+1 ≤ k) hr] at e
  exact hl.pull hm (by omega : i ≤ k) (P.lt hl.npos _) (by rw [move_ge ha]; exact e)

theorem Live.in_block (hl : P.Live) (hm : P.Marked) (hi : i ≤ k)
    (ht : P.root+t < P.n) (ht0 : 0 < t) (ho : P.Ordinary) :
    P.root+i*P.w ≤ (P.expand k).p (P.root+i*P.w+t) 1 := by
  have hc := hl.root_chain hm (show 1 ≤ P.top from hl)
  have e := ho.inside (Nat.le_refl _) (.step hc) (by omega : P.root < P.root+t) (by omega)
  rw [show P.root+i*P.w+t = P.root+t+i*P.w by omega,
    hl.expand_copy (by omega : P.root < P.root+t) ht hi,move_ge e]
  omega

end BM.Table
