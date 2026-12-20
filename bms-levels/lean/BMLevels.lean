import BMCopy
/-!
Strict numerical input. The executable nearest-smaller search takes at
most i parent steps at column i. A zero parent gives level zero, so
positive level jumps can be detected by a single round trip.
-/
namespace BM.Table
set_option autoImplicit false
variable {h n i j r x y z : Nat} {P Q : Table h}

def depth (P : Table h) (i r : Nat) : Nat :=
  if hp : P.p i r = 0 then 0 else P.depth (P.p i r) r + 1
termination_by i
decreasing_by exact P.lt_of_ne hp

theorem depth_zero (hp : P.p i r = 0) : P.depth i r = 0 := by rw [depth, dif_pos hp]
theorem depth_next (hp : P.p i r ≠ 0) : P.depth i r = P.depth (P.p i r) r + 1 := by
  rw [depth, dif_neg hp]

@[simp] theorem depth_eq_zero (P : Table h) (i r : Nat) :
    P.depth i r = 0 ↔ P.p i r = 0 := by
  by_cases hp : P.p i r = 0
  · simp [depth_zero hp,hp]
  simp [depth_next hp,hp]

@[simp] theorem depth_base (P : Table h) (r : Nat) : P.depth 0 r = 0 := depth_zero (P.zero r)

theorem depth_congr (he : ∀ j, j ≤ i → P.p j r = Q.p j r) :
    P.depth i r = Q.depth i r := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => rhs; rw [depth]
    rw [depth, ← he i (Nat.le_refl _)]
    split
    · rfl
    rename_i hp
    have hx := P.lt_of_ne hp
    rw [ih _ hx (fun j hj => he j (by omega))]

theorem Pre.depth (pre : Pre P Q) (hi : i ≤ P.n) (r : Nat) :
    P.depth i r = Q.depth i r := depth_congr fun _ hj => pre.eq (Nat.le_trans hj hi) _

theorem Chain.depth_le (c : Chain P r x y) : P.depth y r ≤ P.depth x r := by
  induction c with
  | refl => exact Nat.le_refl _
  | @step i j _ ih =>
    by_cases hp : P.p i r = 0
    · rw [hp,depth_base] at ih; omega
    rw [depth_next hp]; omega

theorem Chain.depth_lt (c : Chain P r x y) (hy : 0 < y) (hne : x ≠ y) :
    P.depth y r < P.depth x r := by
  have hs := c.next hne
  have := hs.le
  rw [depth_next (by omega : P.p x r ≠ 0)]
  exact Nat.lt_succ_of_le hs.depth_le

theorem Chain.exists_depth (c : Chain P r x y) (hy : 0 < y) {d : Nat}
    (hd : P.depth y r ≤ d) (hd' : d ≤ P.depth x r) :
    ∃ z, Chain P r x z ∧ Chain P r z y ∧ P.depth z r = d := by
  induction c with
  | refl => exact ⟨_,.refl _,.refl _,by omega⟩
  | @step i j c ih =>
    by_cases e : P.depth i r = d
    · exact ⟨i,.refl _,.step c,e⟩
    have := c.le
    have de := depth_next (by omega : P.p i r ≠ 0)
    obtain ⟨z,a,b,c⟩ := ih hy hd (by omega)
    exact ⟨z,.step a,b,c⟩

/-- Scan from v until finding the first strictly smaller level. -/
def seek (prev value : Nat → Nat) (target : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v =>
    if v = 0 then 0 else if value v < target then v else seek prev value target k (prev v)

def row (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, i => i-1
  | r+1, i => seek (row f r) (fun j => f j (r+1)) (f i (r+1)) i (row f r i)

def decode (h n : Nat) (f : Nat → Nat → Nat) : Table h :=
  build h n fun i r => row f r i

variable {f : Nat → Nat → Nat} {prev value : Nat → Nat} {t : Nat}

theorem seek_le (hs : ∀ i, prev i ≤ i) (value : Nat → Nat) (t k x : Nat) :
    seek prev value t k x ≤ x := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [seek]
    split
    · omega
    split
    · exact Nat.le_refl _
    exact Nat.le_trans (ih _) (hs _)

theorem row_le (f : Nat → Nat → Nat) (r i : Nat) : row f r i ≤ i-1 := by
  induction r generalizing i with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [row]
    exact Nat.le_trans (seek_le (fun x => Nat.le_trans (ih x) (Nat.sub_le _ _)) _ _ _ _) (ih _)

@[simp] theorem decode_n (h n : Nat) (f : Nat → Nat → Nat) : (decode h n f).n = n := rfl

theorem decode_p (hi : i ≤ n) (hr : r ≤ h) :
    (decode h n f).p i r = row f r i := by
  by_cases hr0 : r = 0
  · simp [hr0,row]
  have := row_le f r i
  by_cases hi0 : i = 0
  · subst i; rw [zero]; omega
  exact build_p (f := fun i r => row f r i) hi (by omega) hr (by omega)

structure Nearest (P : Table h) (f : Nat → Nat → Nat) : Prop where
  marked : P.Marked
  smaller : ∀ {i r}, 0 < r → P.p i r ≠ 0 → f (P.p i r) r < f i r
  first : ∀ {i r y}, i ≤ P.n → r+1 ≤ h → Chain P r (P.p i r) y →
    P.p i (r+1) < y → f i (r+1) ≤ f y (r+1)

/-- Sufficient fuel gives a path, a strict descent if it finds a nonzero
entry, and a certificate that every earlier candidate was too large. -/
theorem seek_spec (hs : ∀ j, j ≤ x → prev j = P.p j r) {k : Nat} (hx : x < k) :
    let y := seek prev value t k x
    Chain P r x y ∧ (y ≠ 0 → value y < t) ∧
      (∀ z, Chain P r x z → y < z → t ≤ value z) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    simp only [seek]
    by_cases hz : x = 0
    · subst x; simp only [if_true, ne_eq,not_true_eq_false,false_implies,true_and]
      refine ⟨.refl _, fun z c h => ?_⟩
      have := c.le; omega
    rw [if_neg hz]
    by_cases hm : value x < t
    · rw [if_pos hm]
      refine ⟨.refl _,fun _ => hm,fun z c h => ?_⟩
      have := c.le; omega
    rw [if_neg hm,hs x (Nat.le_refl _)]
    have hl := P.lt (by omega : 0 < x) r
    obtain ⟨a,b,c⟩ := ih (x := P.p x r) (fun _ hu => hs _ (by omega)) (by omega)
    refine ⟨.step a,b,fun z d hy => ?_⟩
    by_cases he : z = x
    · subst z; omega
    exact c z (d.next (Ne.symm he)) hy

theorem decode_nearest (h n : Nat) (f : Nat → Nat → Nat) :
    Nearest (decode h n f) f := by
  let P := decode h n f
  have aux : ∀ i r, i ≤ n → r+1 ≤ h → 0 < i →
      Chain P r (P.p i r) (P.p i (r+1)) ∧
      (P.p i (r+1) ≠ 0 → f (P.p i (r+1)) (r+1) < f i (r+1)) ∧
      (∀ z, Chain P r (P.p i r) z → P.p i (r+1) < z → f i (r+1) ≤ f z (r+1)) := by
    intro i r hi hr hip
    have low := row_le f r i
    have eq : ∀ j, j ≤ row f r i → row f r j = P.p j r :=
      fun j hj => (decode_p (by omega : j ≤ n) (by omega : r ≤ h)).symm
    unfold P
    rw [decode_p hi hr, decode_p hi (by omega : r ≤ h), row]
    exact seek_spec eq (by omega)
  refine ⟨Marked.of_ne ?_,?_,?_⟩
  · intro i r hp
    have hb := (decode h n f).bound (Nat.succ_pos _) hp
    exact (aux i r hb.1 hb.2.1 (by omega)).1
  · intro i r hr hp
    cases r with
    | zero => omega
    | succ r =>
      have hb := (decode h n f).bound hr hp
      exact (aux i r hb.1 hb.2.1 (by omega)).2.1 hp
  · intro i r y hi hr c hlt
    have := c.le
    have := (decode h n f).le i r
    exact (aux i r hi hr (by omega)).2.2 y c hlt

theorem Nearest.ordinary (hs : Nearest P f) : P.Ordinary := by
  apply Ordinary.of_ne
  intro i r hp
  let t := P.p i (r+1)
  have hi := P.bound (Nat.succ_pos _) hp
  have ht : 0 < t := Nat.pos_of_ne_zero hp
  have low : f t (r+1) < f i (r+1) := hs.smaller (Nat.succ_pos _) hp
  have aux : ∀ x, Chain P r (P.p i r) x → Chain P r x t → Chain P (r+1) x t := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx c
      by_cases e : x = t
      · rw [e]; exact .refl _
      have lt : t < x := by have := c.le; omega
      have hx' := Nat.le_trans hx.le (Nat.le_trans (P.le i r) hi.1)
      have gt := hs.first hi.1 hi.2.1 hx lt
      have ge : t ≤ P.p x (r+1) := by
        by_cases a : P.p x (r+1) < t
        · have := hs.first hx' hi.2.1 (c.next e) a
          omega
        omega
      have step := hs.marked x hx' r
      exact .step (ih _ (P.lt (by omega) _) (hx.trans (.step step))
        (c.squeeze (.step step) ge))
  exact aux _ (.refl _) (hs.marked _ hi.1 _)

theorem decode_ordinary (h n : Nat) (f : Nat → Nat → Nat) : (decode h n f).Ordinary :=
  (decode_nearest h n f).ordinary

theorem Ordinary.nearest (ho : P.Ordinary) : Nearest P P.depth := by
  refine ⟨ho.marked,?_,?_⟩
  · intro i r _ hp; rw [depth_next hp]; omega
  intro i r y hi _ c hy
  by_cases hp : P.p i (r+1) = 0
  · rw [depth_zero hp]; omega
  have route := ho.interval hi (Chain.one P (r+1) i) (.step c) (Nat.le_of_lt hy)
  have := route.depth_lt (Nat.pos_of_ne_zero hp) (Nat.ne_of_gt hy)
  rw [depth_next hp]
  omega

theorem Nearest.unique (a : Nearest P f) (b : Nearest Q f) (len : P.n = Q.n) : P = Q := by
  have eq : ∀ r, r ≤ h → ∀ i, i ≤ P.n → P.p i r = Q.p i r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr i hi
      have hq : i ≤ Q.n := by omega
      have hw : r ≤ h := by omega
      have hP := a.marked _ hi r
      have hQ := b.marked _ hq r
      have hle := P.le i r
      have x : Chain Q r (Q.p i r) (P.p i (r+1)) := by
        rw [← ih hw i hi]
        exact hP.same fun j _ hj => (ih hw j (by omega)).symm
      have y : Chain P r (P.p i r) (Q.p i (r+1)) := by
        rw [ih hw i hi]
        have := Q.le i r
        exact hQ.same fun j _ hj => ih hw j (by omega)
      rcases Nat.lt_trichotomy (P.p i (r+1)) (Q.p i (r+1)) with e|e|e
      · exact False.elim (Nat.not_lt.mpr (a.first hi hr y e)
            (b.smaller (Nat.succ_pos r) (by omega : Q.p i (r+1) ≠ 0)))
      · exact e
      exact False.elim (Nat.not_lt.mpr (b.first hq hr x e)
        (a.smaller (Nat.succ_pos r) (by omega : P.p i (r+1) ≠ 0)))
  exact Table.ext len fun i _ hi r _ hr => eq _ hr _ hi

theorem Ordinary.roundtrip (ho : P.Ordinary) : decode h P.n P.depth = P :=
  (decode_nearest _ _ _).unique ho.nearest rfl

theorem ordinary_iff_roundtrip :
    P.Ordinary ↔ decode h P.n P.depth = P :=
  ⟨Ordinary.roundtrip,fun e => e ▸ decode_ordinary h P.n P.depth⟩

end BM.Table
