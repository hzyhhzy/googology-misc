import BMPath
/-!
Transport along the shifted copy and the seam.
-/
namespace BM.Table
set_option autoImplicit false

variable {h i j k x y z t r s : Nat} {P Q : Table h}

theorem Chain.turn_old (c : Chain P r x y) (hx : x < P.n) : Chain P.turn r x y :=
  c.same fun _ _ hi => Table.turn_old (Nat.lt_of_le_of_lt hi hx) _

theorem Chain.expand_old (c : Chain P r x y) (hx : x < P.n) (k : Nat) :
    Chain (P.expand k) r x y :=
  c.same fun _ _ hi => Table.expand_old (Nat.lt_of_le_of_lt hi hx) _ _

theorem Live.root_chain (hl : P.Live) (hm : P.Marked) (hr : r ≤ P.top) :
    Chain P r (P.p P.n r) P.root := by
  rw [hl.root_eq]
  exact hm.parents (Nat.le_refl _) hr

theorem Live.root_le (hl : P.Live) (hm : P.Marked) (hr : r ≤ P.top) :
    P.root ≤ P.p P.n r := (hl.root_chain hm hr).le

theorem Live.turn_ret (hl : P.Live) (hm : P.Marked) (hr : r < P.top) :
    Chain P.turn r P.n P.root := by
  apply Chain.step
  rw [hl.turn_seam, seam, if_pos hr]
  exact (hl.root_chain hm (Nat.le_of_lt hr)).turn_old (P.lt hl.npos _)

theorem Live.turn_root_chain (hl : P.Live) (hm : P.Marked) (r : Nat) :
    Chain P.turn r P.n (P.p P.root r) := by
  by_cases hr : r < P.top
  · have c := hl.turn_ret hm hr
    exact c.trans ((Chain.one P r P.root).turn_old hl.lt)
  apply Chain.step
  rw [hl.turn_seam, seam, if_neg hr]
  exact .refl _

theorem Live.turn_moved (hl : P.Live) (hm : P.Marked) (hi : i ≤ P.n) (r : Nat) :
    Chain P.turn r (move P.root P.w i) (move P.root P.w (P.p i r)) := by
  rcases Nat.lt_trichotomy i P.root with hx | hx | hx
  · rw [move_lt hx, move_lt (Nat.lt_of_le_of_lt (P.le _ _) hx)]
    exact (Chain.one P r i).turn_old (Nat.lt_trans hx hl.lt)
  · subst i
    rw [move_self,hl.root_w, move_lt (P.lt hl.pos _)]
    exact hl.turn_root_chain hm _
  rw [move_ge (Nat.le_of_lt hx)]
  apply Chain.step
  rw [hl.turn_copy hx hi]
  exact .refl _

theorem Chain.turn_move (c : Chain P r x y) (hx : x ≤ P.n) (hm : P.Marked) (hl : P.Live) :
    Chain P.turn r (move P.root P.w x) (move P.root P.w y) :=
  c.map _ fun _ _ hi => hl.turn_moved hm (Nat.le_trans hi hx) _

theorem Marked.turn (hm : P.Marked) (hl : P.Live) : P.turn.Marked := by
  intro i hi r
  rw [turn_n] at hi
  have hw := hl.root_w
  rcases Nat.lt_trichotomy i P.n with hlt | heq | hgt
  · rw [turn_old hlt, turn_old hlt]
    exact (hm i (Nat.le_of_lt hlt) r).turn_old (Nat.lt_of_le_of_lt (P.le _ _) hlt)
  · subst i
    rw [hl.turn_seam, hl.turn_seam, seam, seam]
    rcases Nat.lt_trichotomy (r+1) P.top with a | a | a
    · rw [if_pos (by omega : r < P.top), if_pos a]
      exact (hm _ (Nat.le_refl _) _).turn_old (P.lt hl.npos _)
    · rw [if_pos (by omega : r < P.top), if_neg (by omega : ¬ r+1 < P.top)]
      exact ((hl.root_chain hm (by omega : r ≤ P.top)).trans
        (Chain.step (hm _ (Nat.le_of_lt hl.lt) r))).turn_old (P.lt hl.npos _)
    rw [if_neg (by omega : ¬ r < P.top), if_neg (by omega : ¬r+1 < P.top)]
    exact (hm _ (Nat.le_of_lt hl.lt) _).turn_old (Nat.lt_trans (P.lt hl.pos _) hl.lt)
  · let j := i-P.w
    have hj : P.root < j := by unfold j; omega
    have hj' : j ≤ P.n := by unfold j; omega
    rw [show i = j+P.w by unfold j; omega, hl.turn_copy hj hj', hl.turn_copy hj hj']
    exact (hm j hj' r).turn_move (Nat.le_trans (P.le _ _) hj') hm hl

theorem Ordinary.turn (ho : P.Ordinary) (hl : P.Live) : P.turn.Ordinary := by
  intro i hi r
  rw [turn_n] at hi
  have hw := hl.root_w
  rcases Nat.lt_trichotomy i P.n with hlt | heq | hgt
  · rw [turn_old hlt, turn_old hlt]
    exact (ho i (Nat.le_of_lt hlt) r).turn_old (Nat.lt_of_le_of_lt (P.le _ _) hlt)
  · subst i
    rw [hl.turn_seam, hl.turn_seam, seam, seam]
    rcases Nat.lt_trichotomy (r+1) P.top with a | a | a
    · rw [if_pos (by omega : r < P.top), if_pos a]
      exact (ho _ (Nat.le_refl _) _).turn_old (P.lt hl.npos _)
    · rw [if_pos (by omega : r < P.top), if_neg (by omega : ¬r+1 < P.top)]
      have c : Chain P (r+1) (P.p P.n r) P.root := by
        rw [hl.root_eq, ← a]; exact ho _ (Nat.le_refl _) _
      exact (c.trans (.one _ _ _)).turn_old (P.lt hl.npos _)
    rw [if_neg (by omega : ¬r < P.top), if_neg (by omega : ¬r+1 < P.top)]
    exact (ho _ (Nat.le_of_lt hl.lt) _).turn_old (Nat.lt_trans (P.lt hl.pos _) hl.lt)
  · let j := i-P.w
    have hj : P.root < j := by unfold j; omega
    have hj' : j ≤ P.n := by unfold j; omega
    rw [show i = j+P.w by unfold j; omega, hl.turn_copy hj hj', hl.turn_copy hj hj']
    exact (ho j hj' r).turn_move (Nat.le_trans (P.le _ _) hj') ho.marked hl

theorem Marked.pump (hm : P.Marked) (hl : P.Live) (k : Nat) : (P.pump k).Marked := by
  induction k with
  | zero => exact hm
  | succ k ih => exact ih.turn (hl.pump k)

theorem Ordinary.pump (ho : P.Ordinary) (hl : P.Live) (k : Nat) : (P.pump k).Ordinary := by
  induction k with
  | zero => exact ho
  | succ k ih => exact ih.turn (hl.pump k)

theorem Marked.expand (hm : P.Marked) (k : Nat) : (P.expand k).Marked := by
  unfold Table.expand
  split
  · rename_i hl; exact (hm.pump hl _).take _
  exact hm.take _

theorem Ordinary.expand (ho : P.Ordinary) (k : Nat) : (P.expand k).Ordinary := by
  unfold Table.expand
  split
  · rename_i hl; exact (ho.pump hl _).take _
  exact ho.take _

theorem Marked.lower_table (hm : P.Marked) : P.lower.Marked := (hm.expand _).take _
theorem Ordinary.lower (ho : P.Ordinary) : P.lower.Ordinary := (ho.expand _).take _

theorem Marked.desc (hm : P.Marked) (d : Desc P Q) : Q.Marked := by
  induction d with
  | refl => exact hm
  | cons s _ ih =>
    obtain ⟨_,k,rfl⟩ := s
    exact ih (hm.expand k)

theorem Ordinary.desc (ho : P.Ordinary) (d : Desc P Q) : Q.Ordinary := by
  induction d with
  | refl => exact ho
  | cons s _ ih =>
    obtain ⟨_,k,rfl⟩ := s
    exact ih (ho.expand k)

theorem Standard.ordinary (hs : P.Standard) : P.Ordinary := by
  obtain ⟨n,d⟩ := hs
  exact (diag_ordinary h n).desc d

theorem Standard.marked (hs : P.Standard) : P.Marked := hs.ordinary.marked

/-- A complete row chain in each block of the unrolled controller. -/
theorem Chain.pump_move (c : Chain P r x y) (hx : x ≤ P.n) (hm : P.Marked)
    (hl : P.Live) (k : Nat) :
    Chain (P.pump k) r (move P.root (k*P.w) x) (move P.root (k*P.w) y) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h1 : move P.root (k*P.w) x ≤ (P.pump k).n := by
      rw [hl.pump_n]; have := move_high P.root (k*P.w) x; omega
    have aux := ih.turn_move h1 (hm.pump hl k) (hl.pump k)
    rw [hl.pump_root, hl.pump_w, move_move, move_move] at aux
    rw [pump_succ, Nat.succ_mul]
    exact aux

theorem Chain.expand_move (c : Chain P r x y) (hx : x < P.n) (hm : P.Marked)
    (hl : P.Live) (hj : j ≤ k) :
    Chain (P.expand k) r (move P.root (j*P.w) x) (move P.root (j*P.w) y) := by
  have hi : move P.root (j*P.w) x < (P.pump j).n := by
    rw [hl.pump_n]; have := move_high P.root (j*P.w) x; omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← hl.expand_add]
  exact (c.pump_move (Nat.le_of_lt hx) hm hl j).expand_old hi _

theorem Live.pump_ret (hl : P.Live) (hm : P.Marked) (hr : r < P.top) (k : Nat) :
    Chain (P.pump k) r (P.root+k*P.w) P.root := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact .refl _
  | succ k ih =>
    rw [pump_succ, show P.root+(k+1)*P.w = (P.pump k).n by
      rw [hl.pump_n, Nat.succ_mul]; have := hl.root_w; omega]
    have c := (hl.pump k).turn_ret (hm.pump hl _) (by rw [hl.pump_top]; exact hr)
    rw [hl.pump_root] at c
    exact c.trans (ih.turn_old (by rw [hl.pump_n]; have := hl.lt; omega))

theorem Live.expand_ret (hl : P.Live) (hm : P.Marked) (hr : r < P.top) (hj : j ≤ k) :
    Chain (P.expand k) r (P.root+j*P.w) P.root := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← hl.expand_add]
  exact (hl.pump_ret hm hr j).expand_old (by rw [hl.pump_n]; have := hl.lt; omega) _

end BM.Table
