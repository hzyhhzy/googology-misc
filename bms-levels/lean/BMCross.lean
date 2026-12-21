import BMMirror
/-!
A cross-block return is either inherited at the left head, or is
a return to the virtual controller, strictly decreased at its seam.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s u d : Nat} {P Q : Table h}

theorem Live.far (hl : P.Live) (hm : P.Marked) (hij : i < j) (hj : j ≤ k)
    (hb : P.root ≤ b) (hb' : b < P.n) (r : Nat) :
    let y := (P.expand k).p (b+j*P.w) r
    (y < P.root ∨ P.root+j*P.w ≤ y) ∨
      (b = P.root ∧ r < P.top ∧ P.root+i*P.w ≤ y) := by
  dsimp only
  rcases Nat.eq_or_lt_of_le hb with e|e
  · subst b
    by_cases hr : r < P.top
    · obtain _|l := j
      · omega
      have := Nat.mul_le_mul_right P.w (show i ≤ l by omega)
      have := hl.head_low hm hj hr
      exact .inr ⟨rfl,hr,by omega⟩
    rw [hl.expand_head hj (by omega : P.top ≤ r)]
    exact .inl (.inl (P.lt hl.pos _))
  rw [hl.expand_copy e hb' hj]
  left
  unfold move
  split <;> omega

theorem Live.head_pair (hl : P.Live) (hij : i < j) (hj : j ≤ k)
    (hr : P.top ≤ r+1) :
    (P.expand k).InOrder r (P.root+i*P.w) (P.root+j*P.w) := by
  constructor
  · intro s hs _
    rw [hl.expand_head hj (by omega : P.top ≤ s),
      hl.expand_head (by omega : i ≤ k) (by omega : P.top ≤ s)]
    exact Nat.le_refl _
  intro _ t ht ht' _ _ s _ _
  exact Nat.le_of_eq (hl.period (Nat.le_of_lt hij) ht ht' s)

theorem Ordinary.head_later (o : P.Ordinary)
    (ok : P.Pair r P.root b → P.InOrder r P.root b) (hl : P.Live)
    (hij : i < j) (hj : j ≤ k) (hb : P.root ≤ b) (hb' : b < P.n)
    (e : (P.expand k).Pair r (P.root+i*P.w) (b+j*P.w)) :
    (P.expand k).InOrder r (P.root+i*P.w) (b+j*P.w) := by
  have hm := o.marked
  have hi : i ≤ k := by omega
  have ef := e.eq
  have far := hl.far hm hij hj hb hb' (r+1)
  have low : i ≠ 0 → P.top ≤ r+1 := by
    intro hi0
    by_cases hr : r+1 < P.top
    · obtain _|l := i
      · omega
      have := hl.head_low hm hi hr
      have := (P.expand k).lt (by have := hl.pos; omega : 0 < P.root+(l+1)*P.w) (r+1)
      have := Nat.mul_le_mul_right P.w (show l+1 ≤ j by omega)
      dsimp only at far
      omega
    omega
  have left : ∀ s, r < s → (P.expand k).p (P.root+i*P.w) s =
      move P.root (j*P.w) (P.p P.root s) := by
    intro s hs
    rw [move_lt (P.lt hl.pos _)]
    by_cases hi0 : i = 0
    · simp [hi0,expand_old hl.lt]
    exact hl.expand_head hi (by have := low hi0; omega)
  rcases Nat.eq_or_lt_of_le hb with eb|eb
  · subst b
    apply hl.head_pair hij hj
    by_cases hr : r+1 < P.top
    · obtain _|l := j
      · omega
      rw [left (r+1) (by omega),move_lt (P.lt hl.pos _)] at ef
      have := P.lt hl.pos (r+1)
      have := hl.head_low hm hj hr
      omega
    omega
  have c := (hl.across hm hij hj (Nat.le_refl _) hl.lt hb hb' e.path).2.1
  apply mirror_order ok e hl.pos eb (Nat.le_of_lt hb') c left
    (fun s _ => hl.expand_copy eb hb' hj s)
  intro d
  have al : P.Aligned P.root b j k := ⟨hl,eb,hb',hj,.inl hb⟩
  have rv := al.rival d
  rw [move_self] at rv
  apply rv.shift (Nat.add_le_add_left (Nat.mul_le_mul_right P.w (Nat.le_of_lt hij)) _) (by omega)
  intro t ht ht' s _
  exact hl.period (Nat.le_of_lt hij) ht (by omega) _

theorem Good.head_later (o : P.Good) (hl : P.Live)
    (hij : i < j) (hj : j ≤ k) (hb : P.root ≤ b) (hb' : b < P.n)
    (e : (P.expand k).Pair r (P.root+i*P.w) (b+j*P.w)) :
    (P.expand k).InOrder r (P.root+i*P.w) (b+j*P.w) :=
  o.ordinary.head_later (o.order (Nat.zero_le _)) hl hij hj hb hb' e

theorem seam_order_of (ok : P.Pair r a P.n → P.InOrder r a P.n) (hl : P.Live)
    (hi : i+1 ≤ k) (ha : P.root < a) (ha' : a < P.n)
    (hc : Chain P r P.n a) (hr : r+1 < P.top)
    (e : (P.expand k).Pair r (a+i*P.w) (P.n+i*P.w)) :
    (P.expand k).InOrder r (a+i*P.w) (P.n+i*P.w) := by
  have hip : i ≤ k := by omega
  have he := e.eq
  rw [hl.expand_copy ha ha' hip,hl.seam_low hi hr,move_eq_iff] at he
  have pa : P.Pair r a P.n := ⟨e.row,by omega,ha',Nat.le_refl _,hc,he⟩
  have g := ok pa
  have aux : ∀ s, r < s → s ≤ P.top →
      (∀ j, r < j → j < s →
        (P.expand k).p (P.n+i*P.w) j = (P.expand k).p (a+i*P.w) j) →
      move P.root (i*P.w) (P.p P.n s) ≤ (P.expand k).p (a+i*P.w) s := by
    intro s hs hu ep
    rw [hl.expand_copy ha ha' hip,move_le_iff]
    apply g.lead s hs
    intro j hj hj'
    have f := ep _ hj hj'
    rw [hl.seam_low hi (by omega : j < P.top),hl.expand_copy ha ha' hip,move_eq_iff] at f
    exact f
  have strict : ∀ (_ep : ∀ j, r < j → j < P.top →
      (P.expand k).p (P.n+i*P.w) j = (P.expand k).p (a+i*P.w) j),
      (P.expand k).p (P.n+i*P.w) P.top < (P.expand k).p (a+i*P.w) P.top :=
    fun ep => Nat.lt_of_lt_of_le (hl.seam_lt hi) (aux _ (by omega) (Nat.le_refl _) ep)
  constructor
  · intro s hs ep
    rcases Nat.lt_trichotomy s P.top with m|m|m
    · rw [hl.seam_low hi m]
      exact aux s hs (Nat.le_of_lt m) ep
    · subst s; exact Nat.le_of_lt (strict ep)
    have u := strict (fun j hj hj' => ep j hj (by omega))
    rw [ep _ (by omega : r < P.top) m] at u
    omega
  intro et
  have u := strict (fun j hj _ => et _ hj)
  rw [et _ (by omega : r < P.top)] at u
  omega

theorem Good.seam_order (o : P.Good) (hl : P.Live)
    (hi : i+1 ≤ k) (ha : P.root < a) (ha' : a < P.n)
    (hc : Chain P r P.n a) (hr : r+1 < P.top)
    (e : (P.expand k).Pair r (a+i*P.w) (P.n+i*P.w)) :
    (P.expand k).InOrder r (a+i*P.w) (P.n+i*P.w) :=
  seam_order_of (o.order (Nat.zero_le _)) hl hi ha ha' hc hr e

end BM.Table
