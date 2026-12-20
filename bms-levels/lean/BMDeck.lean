import BMSeam
/-!
Inside a copied block every prior edge either stays in the copy or
goes strictly before the anchor. For the last column the first edge
entering [a,v) will be capped. The endpoint v is not in this interval.
-/
namespace BM
set_option autoImplicit false

def sink (a v y : Nat) := if y < a then y else a+(y-v)

def Middle (a v y : Nat) := a ≤ y ∧ y < v

variable {a v y i d : Nat}

instance : Decidable (Middle a v y) := inferInstanceAs (Decidable (a ≤ y ∧ y < v))

theorem sink_lt (hy : y < a) : sink a v y = y := if_pos hy

theorem sink_ge (hav : a ≤ v) (hy : v ≤ y) : sink a v y = y-(v-a) := by
  unfold sink;split <;> omega

theorem sink_middle (hy : Middle a v y) : sink a v y = a := by
  unfold Middle at hy
  unfold sink;split <;> omega

theorem sink_at (hav : a ≤ v) : sink a v v = a := by rw [sink_ge hav (Nat.le_refl _)];omega

@[simp] theorem sink_move (y : Nat) : sink a (a+d) (move a d y) = y := by
  unfold sink move;repeat' first | split | omega

theorem move_sink (hav : a ≤ v) (e : ¬Middle a v y) : move a (v-a) (sink a v y) = y := by
  unfold Middle at e
  unfold move sink;repeat' first | split | omega

theorem no_mid (a d y : Nat) : ¬Middle a (a+d) (move a d y) := by
  unfold Middle move;split <;> omega

theorem sink_target (hav : a ≤ v) (hy : ¬Middle a v y) :
    (sink a v y ≤ i ↔ y ≤ move a (v-a) i) := by
  rw [←move_le_iff (u := a) (d := v-a),move_sink hav hy]

namespace Table
variable {h b j x z r s t k m u : Nat} {P Q A B C G : Table h}

structure Deck (P : Table h) (a v s : Nat) : Prop where
  ordinary : P.Ordinary
  pos : 0 < a
  lt : a < v
  endV : v < P.n
  row : 0 < s
  back : ∀ ⦃r⦄, r < s → Chain P r v a
  high : ∀ ⦃r⦄, s ≤ r → P.p v r = P.p a r
  copy : ∀ ⦃i⦄, v < i → i < P.n → ∀ r, P.p i r = move a (v-a) (P.p (i-(v-a)) r)
  first : v ≤ P.p P.n 1

namespace Deck

theorem an (w : Deck P a v s) : a < P.n := Nat.lt_trans w.lt w.endV

theorem vn (w : Deck P a v s) : 0 < v := Nat.lt_trans w.pos w.lt

theorem av (w : Deck P a v s) : a ≤ v := Nat.le_of_lt w.lt

theorem live (w : Deck P a v s) : P.Live := by
  by_cases l : P.Live
  · exact l
  have := w.first
  rw [inert_last l (Nat.succ_pos _)] at this
  have := w.vn
  omega

theorem clear (w : Deck P a v s) (hi : v < i) (hi' : i < P.n) (r : Nat) :
    ¬ Middle a v (P.p i r) := by
  rw [w.copy hi hi']
  have e := no_mid a (v-a) (P.p (i-(v-a)) r)
  rw [Nat.add_sub_of_le w.av] at e
  exact e

theorem entered (w : Deck P a v s) (hx : x < P.n) (hv : v ≤ x) (hy : Middle a v y)
    (c : Chain P r x y) : r < s ∧ Chain P r v y ∧ Chain P r y a := by
  obtain ⟨z,cz,hz,hm,rest⟩ := c.crossed hy.2 hv
  have hw := Nat.le_trans hy.1 rest.le
  have eq : z = v := by
    rcases Nat.eq_or_lt_of_le hz with eq|ht
    · omega
    exact False.elim (w.clear ht (Nat.lt_of_le_of_lt cz.le hx) r ⟨hw,hm⟩)
  subst z
  have low : r < s := by
    by_cases e : s ≤ r
    · rw [w.high e] at hw
      have := P.lt w.pos r
      omega
    omega
  exact ⟨low,.step rest,(w.back low).squeeze (.step rest) hy.1⟩

theorem first_entry (w : Deck P a v s) (h0 : 0 < r) (hy : Middle a v (P.p P.n r))
    (hprior : ∀ j, 0 < j → j < r → ¬Middle a v (P.p P.n j)) :
    1 < r ∧ r < s ∧ Chain P r v (P.p P.n r) ∧ Chain P r (P.p P.n r) a := by
  have h1 : 1 < r := by
    have f := w.first
    have := hy.2
    by_cases e : r = 1
    · rw [e] at this;omega
    omega
  have c := w.ordinary _ (Nat.le_refl _) (r-1)
  rw [Nat.sub_add_cancel h0] at c
  have he := hprior (r-1) (by omega) (by omega)
  have ge : v ≤ P.p P.n (r-1) := by
    have := c.le;have := hy.1;unfold Middle at he;omega
  exact ⟨h1,w.entered (P.lt w.live.npos _) ge hy c⟩

end Deck
end Table
end BM
