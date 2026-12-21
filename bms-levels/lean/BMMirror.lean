import BMPull
/-!
Comparisons with endpoints in the same copy or with one endpoint
strictly before the repeated interval.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s u d : Nat} {P Q : Table h}

theorem mirror_order (ok : P.Pair r a b → P.InOrder r a b) (e : Q.Pair r x y)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ P.n) (hc : Chain P r b a)
    (ea : ∀ s, r < s → Q.p x s = move u d (P.p a s))
    (eb : ∀ s, r < s → Q.p y s = move u d (P.p b s))
    (v : P.Rival a b → Q.Rival x y) : Q.InOrder r x y := by
  have p : P.Pair r a b := ⟨e.row,ha,hab,hb,hc,by
    apply (move_eq_iff (u := u) (d := d)).mp
    rw [← ea _ (Nat.lt_succ_self r),← eb _ (Nat.lt_succ_self r),e.eq]⟩
  have g := ok p
  have pull : ∀ s, r < s → Q.p y s = Q.p x s → P.p b s = P.p a s := by
    intro s hs f
    rw [ea s hs,eb s hs,move_eq_iff] at f
    exact f
  constructor
  · intro s hs hprev
    rw [ea _ hs,eb _ hs,move_le_iff]
    exact g.lead _ hs (fun j hj hj' => pull j hj (hprev _ hj hj'))
  intro h
  exact v (g.next fun j hj => pull j hj (h _ hj))

theorem Good.mirror (o : P.Good) (e : Q.Pair r x y)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ P.n) (hc : Chain P r b a)
    (ea : ∀ s, r < s → Q.p x s = move u d (P.p a s))
    (eb : ∀ s, r < s → Q.p y s = move u d (P.p b s))
    (v : P.Rival a b → Q.Rival x y) : Q.InOrder r x y :=
  mirror_order (o.order (Nat.zero_le _)) e ha hab hb hc ea eb v

theorem Live.head_low (hl : P.Live) (hm : P.Marked) (hi : i+1 ≤ k) (hr : r < P.top) :
    P.root+i*P.w ≤ (P.expand k).p (P.root+(i+1)*P.w) r := by
  have u := hl.root_le hm (Nat.le_of_lt hr)
  rw [hl.expand_link hi hr,move_ge u]
  omega

theorem Live.or_old (hl : P.Live) (hi : i ≤ k) (hb : b < P.n)
    (hx : b = P.root → i ≠ 0 → P.top ≤ r) :
    (P.expand k).p (move P.root (i*P.w) b) r = move P.root (i*P.w) (P.p b r) := by
  by_cases e : i = 0
  · simp [e,expand_old hb]
  rcases Nat.lt_trichotomy b P.root with f|f|f
  · rw [move_lt f,expand_old hb,move_lt (Nat.lt_of_le_of_lt (P.le _ _) f)]
  · subst b
    rw [move_self,hl.expand_head hi (hx rfl e),move_lt (P.lt hl.pos _)]
  rw [move_ge (Nat.le_of_lt f),hl.expand_copy f hb hi]

theorem Ordinary.aligned (o : P.Ordinary)
    (ok : P.Pair r a b → P.InOrder r a b) (d : P.Aligned a b i k)
    (e : (P.expand k).Pair r (move P.root (i*P.w) a) (b+i*P.w)) :
    (P.expand k).InOrder r (move P.root (i*P.w) a) (b+i*P.w) := by
  have hl := d.live
  have ha := d.lt
  have hb := d.last
  have hi := d.index
  have old : move P.root (i*P.w) b = b+i*P.w := by
    rcases d.block with h|h
    · exact move_ge h _
    simp [h]
  have pos : 0 < a := by
    by_cases ha0 : a = 0
    · have f := e.pos
      rw [ha0,move_lt hl.pos] at f
      omega
    omega
  have hc := hl.pull o.marked hi hb (r := r) (a := a) (by rw [old]; exact e.path)
  apply mirror_order (u := P.root) (d := i*P.w) ok e pos ha (Nat.le_of_lt hb) hc _ _ d.rival
  · intro s hs
    apply hl.or_old hi (by omega)
    intro h h'
    subst a
    obtain _|j := i
    · contradiction
    by_cases m : r+1 < P.top
    · have f := e.eq
      rw [move_self,hl.expand_copy ha hb hi] at f
      have u := hl.head_low o.marked hi m
      have l := (P.expand k).lt (by have := hl.pos; omega : 0 < P.root+(j+1)*P.w) (r+1)
      unfold move at f
      split at f <;> omega
    omega
  intro s hs
  rw [← old]
  apply hl.or_old hi hb
  intro h h'
  subst b
  obtain _|j := i
  · contradiction
  by_cases m : r+1 < P.top
  · have f := e.eq
    rw [move_lt ha,expand_old (by omega : a < P.n)] at f
    have u := hl.head_low o.marked hi m
    have l := P.lt pos (r+1)
    omega
  omega

theorem Good.aligned (o : P.Good) (d : P.Aligned a b i k)
    (e : (P.expand k).Pair r (move P.root (i*P.w) a) (b+i*P.w)) :
    (P.expand k).InOrder r (move P.root (i*P.w) a) (b+i*P.w) :=
  o.ordinary.aligned (o.order (Nat.zero_le _)) d e

theorem Good.same (o : P.Good) (hl : P.Live) (hi : i ≤ k)
    (ha : P.root ≤ a) (hab : a < b) (hb : b < P.n)
    (e : (P.expand k).Pair r (a+i*P.w) (b+i*P.w)) :
    (P.expand k).InOrder r (a+i*P.w) (b+i*P.w) := by
  rw [← move_ge ha] at e ⊢
  exact o.aligned ⟨hl,hab,hb,hi,.inl (by omega)⟩ e

theorem Good.first (o : P.Good) (hl : P.Live) (hb : b < P.n)
    (e : (P.expand k).Pair r a b) : (P.expand k).InOrder r a b := by
  have d : P.Aligned a b 0 k := ⟨hl,e.lt,hb,Nat.zero_le _,.inr rfl⟩
  simpa using o.aligned d (r := r) (by simpa using e)

end BM.Table
