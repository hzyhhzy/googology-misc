import BMForest
/-!
The shift formula for ordinary numerical BM4. The proof applies to all
marked tables if entries are taken to be their parent depths.
-/

namespace BM.Table
set_option autoImplicit false
variable {h n i j k x y z r : Nat} {P Q : Table h}

def shift (P : Table h) (r : Nat) := P.depth P.n r - P.depth P.root r

def gain (P : Table h) (i r : Nat) : Nat :=
  if r < P.top ∧ P.Chain r i P.root then P.shift r else 0

theorem gain_zero (hx : x < P.root) (r : Nat) : P.gain x r = 0 := by
  apply if_neg
  intro a
  exact Nat.not_lt_of_le a.2.le hx

theorem gain_step (hx : P.root < x) (r : Nat) : P.gain x r = P.gain (P.p x r) r := by
  have e : P.Chain r x P.root ↔ P.Chain r (P.p x r) P.root :=
    ⟨fun c => c.next (Nat.ne_of_gt hx),Chain.step⟩
  simp only [gain,e]

theorem Live.head_gain (hl : P.Live) (hm : P.Marked) (hr : r < P.top) :
    P.gain P.root r = P.shift r ∧ P.gain (P.p P.n r) r = P.shift r ∧
      P.depth P.root r + P.shift r = P.depth P.n r := by
  have c := hl.root_chain hm (Nat.le_of_lt hr)
  refine ⟨if_pos ⟨hr,.refl _⟩, if_pos ⟨hr,c⟩, ?_⟩
  exact Nat.add_sub_of_le (Chain.step c : Chain P r P.n P.root).depth_le

theorem expand_depth_old (hi : i < P.n) (k r : Nat) :
    (P.expand k).depth i r = P.depth i r :=
  depth_congr fun _ hj => expand_old (Nat.lt_of_le_of_lt hj hi) k r

private theorem Live.shift_at_head (hl : P.Live) (hm : P.Marked) (r : Nat)
    (hj : j+1 ≤ k)
    (prev : ∀ i, i < P.n → (P.expand k).depth (move P.root (j*P.w) i) r =
        P.depth i r + j*P.gain i r) :
    (P.expand k).depth (P.root+(j+1)*P.w) r =
        P.depth P.root r + (j+1)*P.gain P.root r := by
  by_cases hr : r < P.top
  · have hp := hl.root_le hm (Nat.le_of_lt hr)
    have hz := hl.pos
    have h1 := hl.expand_link hj hr
    have h2 := move_low P.root (j*P.w) (P.p P.n r)
    obtain ⟨a,b,c⟩ := hl.head_gain hm hr
    rw [depth_next (by omega : (P.expand k).p (P.root+(j+1)*P.w) r ≠ 0),h1,
      prev _ (P.lt hl.npos _),a,b,Nat.succ_mul]
    have e := depth_next (by omega : P.p P.n r ≠ 0)
    omega
  have hl' := hl.expand_head hj (Nat.le_of_not_lt hr)
  have g0 : P.gain P.root r = 0 := if_neg (fun a => hr a.1)
  rw [g0,Nat.mul_zero,Nat.add_zero]
  by_cases hz : P.p P.root r = 0
  · rw [depth_zero (hl'.trans hz),depth_zero hz]
  have hl1 := Nat.lt_trans (P.lt hl.pos r) hl.lt
  rw [depth_next (hl'.symm ▸ hz),hl',expand_depth_old hl1,depth_next hz]

theorem Live.expand_depth (hl : P.Live) (hm : P.Marked) (hj : j ≤ k)
    (r : Nat) (hi : i < P.n) :
    (P.expand k).depth (move P.root (j*P.w) i) r = P.depth i r + j*P.gain i r := by
  induction j generalizing i with
  | zero => simpa using expand_depth_old hi k r
  | succ j prev =>
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases Nat.lt_trichotomy i P.root with hlt | heq | hgt
      · rw [move_lt hlt, gain_zero hlt, Nat.mul_zero, Nat.add_zero, expand_depth_old hi]
      · subst i
        rw [move_self]
        exact hl.shift_at_head hm _ hj (fun i hi => prev (by omega) hi)
      have hx := hl.expand_copy hgt hi hj r
      rw [move_ge (Nat.le_of_lt hgt),gain_step hgt]
      by_cases hz : P.p i r = 0
      · have ez := hx.trans (by rw [hz, move_lt hl.pos])
        rw [depth_zero ez,depth_zero hz,hz,gain_zero hl.pos,Nat.mul_zero,Nat.add_zero]
      have hl1 := P.lt_of_ne hz
      have hl2 := move_low P.root ((j+1)*P.w) (P.p i r)
      have hne : (P.expand k).p (i+(j+1)*P.w) r ≠ 0 := by
        rw [hx]; omega
      rw [depth_next hne,hx,ih _ hl1 (by omega),depth_next hz]
      omega

theorem Live.expand_level (hl : P.Live) (hm : P.Marked) (hj : j ≤ k)
    (r : Nat) (lo : P.root ≤ i) (hi : i < P.n) :
    (P.expand k).depth (i+j*P.w) r = P.depth i r + j*P.gain i r := by
  rw [← move_ge lo, hl.expand_depth hm hj r hi]

/-- A finite column formula for the numeric k-th expansion. -/
def numbers (P : Table h) := cols (h := h) P.n P.depth

def basic (P : Table h) (k : Nat) : List (List Nat) :=
  let front := P.drop.numbers
  if P.Live then
    front ++ (List.range k).flatMap fun j =>
      (List.range P.w).map fun y =>
        let i := P.root+y
        (List.range h).map fun r => P.depth i (r+1) + (j+1)*P.gain i (r+1)
  else front

@[simp] theorem numbers_length (P : Table h) : P.numbers.length = P.n := by
  simp [numbers,cols]

theorem numbers_pre (p : Pre P Q) : Q.numbers.take P.n = P.numbers := by
  simp only [numbers,cols,← List.map_take,List.take_range,Nat.min_eq_left p.le]
  apply List.map_congr_left
  intro i hi
  have hx := List.mem_range.mp hi
  congr 1
  funext r
  exact (p.depth (Nat.succ_le_of_lt hx) _).symm

theorem numbers_block (hl : P.Live) (hm : P.Marked) (k : Nat) :
    (P.expand (k+1)).numbers = (P.expand k).numbers ++
    (List.range P.w).map fun y =>
      (List.range h).map fun r => P.depth (P.root+y) (r+1) + (k+1)*P.gain (P.root+y) (r+1) := by
  have hs := numbers_pre (P.expand_pre (Nat.le_succ k))
  conv => lhs; rw [← List.take_append_drop (P.expand k).n (P.expand (k+1)).numbers, hs]
  congr 1
  have len : (P.expand (k+1)).n = (P.expand k).n + P.w := by
    rw [hl.expand_n,hl.expand_n,Nat.succ_mul,Nat.add_assoc]
  simp only [numbers,cols,len,← List.map_drop,List.range_add,List.drop_left' List.length_range,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hx := List.mem_range.mp hi
  have hw := hl.root_w
  have hp := hl.npos
  simp only [Function.comp_apply]
  congr 1
  funext r
  rw [show (P.expand k).n + i + 1 = (P.root+i)+(k+1)*P.w by
        rw [hl.expand_n,Nat.succ_mul]; omega]
  exact hl.expand_level hm (Nat.le_refl _) _ (by omega) (by omega)

theorem basic_eq (P : Table h) (hm : P.Marked) (k : Nat) :
    P.basic k = (P.expand k).numbers := by
  by_cases hl : P.Live
  · induction k with
    | zero => simp [basic,hl]
    | succ k ih =>
      rw [numbers_block hl hm,← ih]
      simp [basic,hl,List.range_succ]
  rw [basic,if_neg hl,inert hl]

end BM.Table
