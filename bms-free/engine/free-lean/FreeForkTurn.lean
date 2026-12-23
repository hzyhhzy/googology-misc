import FreeFork
/-! Transport a depth bound through one copying step. -/
namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j x y z k : Nat} {d e : Nat → Nat}

theorem At.map (a : At P d k i) (t : Nat → Nat)
    (zero : t 0 = 0) (inc : ∀ ⦃x y⦄, x < y → t x < t y)
    (edges : ∀ r, Q.p (t i) r = t (P.p i r))
    (bases : ∀ ⦃j⦄, j ≤ i → home Q (t j) = t (home P j))
    (value : e (t i) = d i)
    (depths : ∀ ⦃j⦄, j ≤ i → home P j < j → e (t j) = d j) :
    At Q e k (t i) := by
  have mono {x y} (h : x ≤ y) : t x ≤ t y := by
    rcases Nat.eq_or_lt_of_le h with rfl | l
    · exact Nat.le_refl _
    exact Nat.le_of_lt (inc l)
  have reflt {x y} (h : t x < t y) : x < y := by
    apply Nat.lt_of_not_le
    exact fun z => Nat.not_le_of_lt h (mono z)
  have rev {x} (h : 0 < t x) : 0 < x := by rw [←zero] at h; exact reflt h
  constructor
  · rw [value]; exact a.cap
  · rw [edges,bases (P.le _ _),a.third]
  · rw [edges,edges,bases (P.le _ _)]
    exact fun h g => congrArg t (a.group (rev h) (rev g))
  · rw [edges,bases (P.le _ _)]
    exact fun f => inc (a.low (rev f))
  · rw [edges,edges,bases (P.le _ _)]
    exact fun f => mono (a.past (rev f))
  · rw [edges,edges,bases (P.le _ _),bases (P.le _ _)]
    exact fun f => mono (a.order (rev f))
  · rw [edges,bases (P.le _ _),value]
    intro y
    rw [depths (P.le _ _) (reflt y)]
    exact a.depth (reflt y)

theorem Cert.drop (a : Cert P d k) : Cert P.drop d k := by
  intro i hi
  rw [drop_n] at hi
  by_cases p : i < P.n
  · apply (a (Nat.le_of_lt p)).map (e := d) id rfl (fun _ _ l => l)
      (drop_p p) _ rfl (fun _ _ _ => rfl)
    intro j jh
    simp only [id_eq,home,drop_p (Nat.lt_of_le_of_lt jh p)]
  have e : i = 0 := by omega
  subst i
  have z := (a (Nat.zero_le _)).cap
  exact ⟨z,by simp,by simp,by simp,by simp,by simp,by simp⟩

def nextD (P : Table 3) (d : Nat → Nat) (i : Nat) :=
  if i < P.n then d i else
  if i = P.n ∧ P.top = 3 then d P.n else d (i-P.w)

theorem d_old (hi : i < P.n) : nextD P d i = d i := if_pos hi

theorem base_old (hi : i < P.n) : home P.turn i = home P i := by
  simp only [home,turn_old hi]

theorem base_move (l : P.Live) (hi : i ≤ P.n) :
    home P.turn (move P.root P.w i) = move P.root P.w (home P i) := by
  unfold home
  rw [Demotion.high_move l hi]
  by_cases t : P.p i 3 = 0
  · rw [t,move_lt l.pos,if_pos rfl,if_pos rfl]
  have : 0 < move P.root P.w (P.p i 3) :=
    Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero t) (move_low _ _ _)
  rw [if_neg (Nat.ne_of_gt this),if_neg t]

theorem d_copy (l : P.Live) (hi : P.root < i) :
    nextD P d (i+P.w) = d i := by
  have s := l.root_w
  simp only [nextD,if_neg (by omega : ¬i+P.w < P.n),
    if_neg (by omega : ¬(i+P.w = P.n ∧ P.top = 3)),Nat.add_sub_cancel]

theorem d_move (a : Cert P d k) (l : P.Live) (b : home P i < i) :
    nextD P d (move P.root P.w i) = d i := by
  rcases Nat.lt_trichotomy i P.root with h|h|h
  · rw [move_lt h,d_old (Nat.lt_trans h l.lt)]
  · subst i
    have nt : P.top ≠ 3 := by
      intro t
      have c := (a (Nat.le_refl _)).third
      rw [show P.p P.n 3 = P.root by rw [l.root_eq,t]] at c
      omega
    have r := l.root_w
    rw [move_self,r,nextD,if_neg (Nat.lt_irrefl _),if_neg (fun h => nt h.2),
      show P.n-P.w=P.root by omega]
  rw [move_ge (Nat.le_of_lt h),d_copy l h]

theorem At.seam (a : Cert P d k) (l : P.Live) : At P.turn (nextD P d) k P.n := by
  have low (r : Nat) : P.p P.root r < P.n := Nat.lt_trans (P.lt l.pos r) l.lt
  have high (r : Nat) : P.p P.n r < P.n := P.lt l.npos r
  have first := a (Nat.le_of_lt l.lt)
  have last := a (Nat.le_refl _)
  have w := l.root_w
  have n : P.n - P.w = P.root := by omega
  have v := P.top_le
  have t : 0 < P.top := l
  have b : P.top = 1 ∨ P.top = 2 ∨ P.top = 3 := by omega
  rcases b with u|u|u
  · have val : nextD P d P.n = d P.root := by simp [nextD,u,n]
    constructor <;> simp only [l.turn_seam,BM.Table.seam,u,val,
      base_old (low _),d_old (low _),show ¬ 1 < 1 by decide,show ¬ 2 < 1 by decide,
      show ¬ 3 < 1 by decide,if_false]
    · exact first.cap
    · exact first.third
    · exact first.group
    · exact first.low
    · exact first.past
    · exact first.order
    · exact first.depth
  · have val : nextD P d P.n = d P.root := by simp [nextD,u,n]
    have e := last.order
    rw [←u,←l.root_eq] at e
    constructor <;> simp only [l.turn_seam,BM.Table.seam,u,val,
      base_old (low _),base_old (high _),d_old (low _),show 1 < 2 by decide,
      show ¬ 2 < 2 by decide,show ¬ 3 < 2 by decide,if_true,if_false]
    · exact first.cap
    · exact first.third
    · exact first.group
    · exact last.low
    · exact fun g => Nat.le_trans (lo_le _ _) (e g)
    · exact fun g => Nat.le_trans first.mid (e g)
    · exact first.depth
  have val : nextD P d P.n = d P.n := by simp [nextD,u]
  have hz := last.third
  rw [show P.p P.n 3 = P.root by rw [l.root_eq,u]] at hz
  have h : P.p P.root 3 = 0 := by
    by_cases g : P.p P.root 3 = 0
    · exact g
    rw [at_home (Nat.pos_of_ne_zero g)] at hz
    have := P.lt l.pos 3
    omega
  constructor <;> simp only [l.turn_seam,BM.Table.seam,u,val,
    h,base_old (high _),d_old (high _),show 1 < 3 by decide,show 2 < 3 by decide,
    show ¬ 3 < 3 by decide,if_true,if_false]
  · exact last.cap
  · exact home_zero _
  · intro t;omega
  · exact last.low
  · intro;exact Nat.zero_le _
  · exact last.order
  · exact last.depth

theorem Cert.turn (a : Cert P d k) (l : P.Live) : Cert P.turn (nextD P d) k := by
  intro i hi
  rcases Demotion.addr l hi with h | ⟨j,hx,hy,rfl⟩
  · apply (a (Nat.le_of_lt h)).map (e := nextD P d) id rfl (fun _ _ m => m)
      (turn_old h) _ (d_old h) _
    · intro j p; exact base_old (Nat.lt_of_le_of_lt p h)
    · intro j p _; exact d_old (Nat.lt_of_le_of_lt p h)
  rcases Nat.eq_or_lt_of_le hx with h | h
  · rw [←h,move_self,l.root_w]
    exact At.seam a l
  apply (a hy).map (e := nextD P d) (move P.root P.w) (move_lt l.pos _) (fun _ _ m => move_mono m)
  · intro r
    rw [move_ge hx,l.turn_copy h hy]
  · intro x m;exact base_move l (Nat.le_trans m hy)
  · rw [move_ge hx,d_copy l h]
  · intro x _ m;exact d_move a l m

theorem Cert.expand (a : Cert P d k) (x : Nat) : ∃ e, Cert (P.expand x) e k := by
  by_cases l : P.Live
  · rw [l.expand]
    suffices ∃ e, Cert (P.pump x) e k by obtain ⟨e,h⟩ := this;exact ⟨e,h.drop⟩
    induction x with
    | zero => exact ⟨d,a⟩
    | succ i ih =>
      obtain ⟨e,h⟩ := ih
      exact ⟨_,h.turn (l.pump i)⟩
  rw [inert l]
  exact ⟨_,a.drop⟩

theorem Cert.desc (a : Cert P d k) (s : Desc P Q) : ∃ e, Cert Q e k := by
  induction s generalizing d with
  | refl => exact ⟨d,a⟩
  | cons b _ ih =>
    obtain ⟨_,j,rfl⟩ := b
    obtain ⟨e,h⟩ := a.expand j
    exact ih h

end BM.Table.Free.Fork
