import SCGDepth

/-! The tail of a matched pair of cycles is a reverse transpose of an m by d
rectangle. Its top rows and bottom columns will also supply disjoint connected
sets with all the cross adjacencies. -/
namespace SCG.Graph
noncomputable section
namespace Drum
variable {n r m d : ℕ}

structure Layout (n r m d : ℕ) : Prop where
  pref : 2 ≤ r
  rows : 3 ≤ m
  cols : 2 ≤ d
  len : n = r + d*m

namespace Layout
variable (h : Layout n r m d)

theorem block_lt {x y : ℕ} (hx : x < m) (hy : y < d) : d*x + y < d*m := by
  have e := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hx)
  rw [Nat.mul_succ] at e
  omega

theorem block_inj {x y z w : ℕ} (hy : y < d) (hw : w < d)
    (eq : d*x+y = d*z+w) : x = z ∧ y = w := by
  have nm : 0 < d := by omega
  have k := congrArg (· / d) eq
  rw [Nat.mul_add_div nm,Nat.div_eq_of_lt hy,Nat.mul_add_div nm,Nat.div_eq_of_lt hw] at k
  have l : x = z := k
  subst z
  exact ⟨rfl,by omega⟩

include h
theorem tail : 4 ≤ d*m := by
  exact le_trans (by decide : 4 ≤ 2*3) (Nat.mul_le_mul h.cols h.rows)

theorem room : r+4 ≤ n := by have := h.tail; have := h.len; omega

theorem decompose (i : Fin n) (l : r ≤ i.val) :
    ∃ x y : ℕ, x < m ∧ y < d ∧ i.val = r + (d*x+y) := by
  have w := h.cols
  refine ⟨(i.val-r)/d,(i.val-r)%d,(Nat.div_lt_iff_lt_mul (by omega)).mpr ?_,
    Nat.mod_lt _ (by omega),?_⟩
  · rw [Nat.mul_comm m d]
    have := h.len
    omega
  rw [Nat.div_add_mod]; omega

theorem flipped_lt {x y} (hx : x < m) (hy : y < d) : m*y+x < n-r := by
  have k := block_lt hy hx
  rw [Nat.mul_comm m d] at k
  rw [h.len]
  omega

def value (n r m d i : ℕ) : ℕ :=
  if i < r then i else n-1 - (m*((i-r)%d) + (i-r)/d)

theorem value_at {i x y : ℕ} (hx : x < m) (hy : y < d) (eq : i = r + (d*x+y)) :
    value n r m d i + (m*y+x) = n-1 := by
  have a := h.flipped_lt hx hy
  have b := h.cols
  subst i
  rw [value,if_neg (by omega),Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt hy,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt hy]
  omega

theorem val_lt (i : Fin n) : value n r m d i < n := by
  have := h.room
  unfold value
  split
  · exact i.isLt
  exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)

theorem lower (i : Fin n) (l : r ≤ i.val) : r ≤ value n r m d i := by
  obtain ⟨x,y,hx,hy,rfl'⟩ := h.decompose i l
  have := h.value_at hx hy rfl'
  have := h.flipped_lt hx hy
  omega

def function (h : Layout n r m d) (i : Fin n) : Fin n := ⟨_,h.val_lt i⟩

theorem inj : Function.Injective h.function := by
  intro i j e
  have k : value n r m d i = value n r m d j := congrArg Fin.val e
  apply Fin.ext
  rcases lt_or_ge i.val r with hi|hi <;> rcases lt_or_ge j.val r with hj|hj
  · simpa only [value,if_pos hi,if_pos hj] using k
  · have := h.lower j hj
    have l : value n r m d i = i := if_pos hi
    omega
  · have := h.lower i hi
    have l : value n r m d j = j := if_pos hj
    omega
  obtain ⟨x,y,hx,hy,ex⟩ := h.decompose i hi
  obtain ⟨z,w,hz,hw,ez⟩ := h.decompose j hj
  have u := h.value_at hx hy ex
  have v := h.value_at hz hw ez
  obtain ⟨rfl,rfl⟩ := block_inj hx hz (show m*y+x = m*w+z by omega)
  exact ex.trans ez.symm

def perm (h : Layout n r m d) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective h.function (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨h.inj,rfl⟩)

theorem perm_lt {i : Fin n} (l : i.val < r) : h.perm i = i := Fin.ext (if_pos l)

theorem perm_at {i : Fin n} {x y : ℕ} (hx : x < m) (hy : y < d)
    (eq : i.val = r + (d*x+y)) : (h.perm i).val + (m*y+x) = n-1 :=
  h.value_at hx hy eq

theorem perm_ge (i : Fin n) (l : r ≤ i.val) : r ≤ (h.perm i).val := h.lower _ l

theorem first {i : Fin n} (e : i.val = r) : (h.perm i).val = n-1 := by
  have a := h.rows
  have b := h.cols
  have t := h.perm_at (i := i) (x := 0) (y := 0) (by omega) (by omega) (by simp [e])
  simpa using t

theorem last {i : Fin n} (e : i.val + 1 = n) : (h.perm i).val = r := by
  have a := h.rows
  have b := h.cols
  have w := h.len
  have kd : d*(m-1) + d = d*m := by rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have km : m*(d-1) + m = d*m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),Nat.mul_comm]
  have t := h.perm_at (i := i) (x := m-1) (y := d-1) (by omega) (by omega) (by omega)
  omega

theorem line {i j : Fin n} (l : r ≤ i.val) (e : i.val+1 = j.val) :
    ¬ Near (h.perm i) (h.perm j) := by
  have hi := h.perm_ge i l
  have hj := h.perm_ge j (by omega)
  have a := h.rows
  have b := h.cols
  have z := h.pref
  have w := h.len
  obtain ⟨x,y,hx,hy,ex⟩ := h.decompose i l
  have u := h.perm_at hx hy ex
  rw [near_eq]
  by_cases c : y+1 < d
  · have v := h.perm_at (i := j) hx c (by omega)
    rw [Nat.mul_succ] at v
    omega
  have e' : j.val = r + (d*(x+1)+0) := by rw [Nat.mul_succ]; omega
  have xx : x+1 < m := by
    by_contra! bad
    have := Nat.mul_le_mul_left d bad
    omega
  have v := h.perm_at (i := j) xx (y := 0) (by omega) e'
  rw [Nat.mul_zero] at v
  have pos : m ≤ m*y := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ y by omega)
  have scale : 3 ≤ m*y := by
    have mm : 3 ≤ m := by omega
    omega
  omega

theorem stripe : Stripe h.perm r := by
  have left := h.pref
  have rgt := h.room
  refine ⟨left,by omega,by omega,fun _ => h.perm_lt,?_⟩
  intro i j l ne
  rcases (near_eq i j).mp ne with e|e|⟨e,k⟩|⟨e,k⟩
  · exact h.line l e
  · by_cases g : r ≤ j.val
    · exact fun m => h.line g e m.symm
    rw [near_eq,h.perm_lt (show j.val < r by omega),h.first (show i.val = r by omega)]
    omega
  · rw [near_eq,h.last e,h.perm_lt (show j.val < r by omega)]
    omega
  · omega

#print axioms stripe

end Layout
end Drum
end
end SCG.Graph
