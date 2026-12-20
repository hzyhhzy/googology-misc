import BMInside
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

def cutAt (P : Table h) (a v : Nat) :=
  first (fun r => decide (Middle a v (P.p P.n r))) h

def project (P : Table h) (a v : Nat) :=
  build h (P.n-(v-a)) fun i r =>
    if i < P.n-(v-a) then P.p i r
    else if 0 < P.cutAt a v ∧ P.cutAt a v < r then 0 else sink a v (P.p P.n r)

@[simp] theorem project_n (P : Table h) (a v : Nat) :
    (P.project a v).n = P.n-(v-a) := rfl

theorem cutAt_hit (e : 0 < P.cutAt a v) : Middle a v (P.p P.n (P.cutAt a v)) :=
  of_decide_eq_true (first.hit (Nat.ne_of_gt e))

theorem cutAt_miss (hr : 0 < r) (e : r < P.cutAt a v) : ¬Middle a v (P.p P.n r) :=
  fun z => first.earlier hr e (decide_eq_true z)

theorem cutAt_found (ha : 0 < a) (hr : 0 < r) (d : Middle a v (P.p P.n r)) :
    0 < P.cutAt a v ∧ P.cutAt a v ≤ r := by
  have hh := (P.bound hr (Nat.ne_of_gt (Nat.lt_of_lt_of_le ha d.1))).2.1
  have hx := (first.spec (fun r => decide (Middle a v (P.p P.n r))) h).2.2
    r hr hh (decide_eq_true d)
  exact ⟨Nat.pos_of_ne_zero hx.1,hx.2⟩

theorem cutAt_spec (ha : 0 < a) :
    P.cutAt a v = 0 ↔ ∀ r, 0 < r → ¬Middle a v (P.p P.n r) := by
  constructor
  · intro e r hr d
    have := (cutAt_found ha hr d).1
    omega
  intro f
  by_cases e : P.cutAt a v = 0
  · exact e
  exact False.elim (f _ (Nat.pos_of_ne_zero e) (cutAt_hit (Nat.pos_of_ne_zero e)))

theorem project_past (P : Table h) (hi : i < (P.project a v).n) (r : Nat) :
    (P.project a v).p i r = P.p i r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  rw [project_n] at hi
  unfold project
  rw [build_p (Nat.le_of_lt hi) (by omega) (by omega)]
  · rw [if_pos hi]
  rw [if_pos hi];exact P.lt (by omega) _

theorem project_last (ha : 0 < a) (hav : a ≤ v) (hv : v < P.n) (hr : 0 < r) :
    (P.project a v).p (P.project a v).n r =
    if 0 < P.cutAt a v ∧ P.cutAt a v < r then 0 else sink a v (P.p P.n r) := by
  by_cases hh : h < r
  · rw [above _ hh,above _ hh,sink_lt ha]
    simp
  rw [project_n]
  unfold project
  rw [build_p (Nat.le_refl _) hr (by omega)]
  · rw [if_neg (Nat.lt_irrefl _)]
  have := P.lt (by omega : 0 < P.n) r
  rw [if_neg (Nat.lt_irrefl _)]
  unfold sink
  repeat' first | split | omega

theorem project_clear (ha : 0 < a) (hav : a ≤ v) (hv : v < P.n)
    (e : P.cutAt a v = 0) (hr : 0 < r) :
    (P.project a v).p (P.project a v).n r = sink a v (P.p P.n r) := by
  rw [project_last ha hav hv hr,e,if_neg (by omega)]

namespace Deck

theorem past (w : Deck P a v s) : a < (P.project a v).n := by
  rw [project_n];have := w.av;have := w.endV;omega

theorem short (w : Deck P a v s) : (P.project a v).n < P.n := by
  rw [project_n];have := w.lt;have := w.endV;omega

theorem cut (w : Deck P a v s) (e : 0 < P.cutAt a v) :
    1 < P.cutAt a v ∧ P.cutAt a v < s ∧
    Chain P (P.cutAt a v) v (P.p P.n (P.cutAt a v)) ∧
    Chain P (P.cutAt a v) (P.p P.n (P.cutAt a v)) a :=
  w.first_entry e (cutAt_hit e) (fun _ hr he => cutAt_miss hr he)

theorem zeroed (w : Deck P a v s) (e : 0 < P.cutAt a v) (hr : P.cutAt a v < r) :
    (P.project a v).p (P.project a v).n r = 0 := by
  rw [project_last w.pos w.av w.endV (by omega : 0 < r),if_pos ⟨e,hr⟩]

theorem sent (w : Deck P a v s) (hr : 0 < r) (e : 0 < P.cutAt a v → r ≤ P.cutAt a v) :
    (P.project a v).p (P.project a v).n r = sink a v (P.p P.n r) := by
  rw [project_last w.pos w.av w.endV hr,if_neg (by omega)]

theorem atCut (w : Deck P a v s) (e : 0 < P.cutAt a v) :
    (P.project a v).p (P.project a v).n (P.cutAt a v) = a := by
  rw [w.sent e (by omega),sink_middle (cutAt_hit e)]

theorem fresh (w : Deck P a v s) (hr : 0 < r) (e : 0 < P.cutAt a v → r < P.cutAt a v) :
    ¬ Middle a v (P.p P.n r) := by
  intro d
  have c := cutAt_found w.pos hr d
  omega

theorem exact (w : Deck P a v s) (hr : 0 < r) (e : 0 < P.cutAt a v → r < P.cutAt a v) :
    move a (v-a) ((P.project a v).p (P.project a v).n r) = P.p P.n r := by
  rw [w.sent hr (by omega),move_sink w.av (w.fresh hr e)]

theorem one (w : Deck P a v s) :
    (P.project a v).p (P.project a v).n 1 = P.p P.n 1 - (v-a) := by
  rw [w.sent (by omega : 0 < 1) (by omega),sink_ge w.av w.first]

theorem projects (w : Deck P a v s) :
    a ≤ (P.project a v).p (P.project a v).n 1 := by
  rw [w.one];have := w.av;have := w.first;omega

theorem positive (w : Deck P a v s) : (P.project a v).Live := by
  by_cases l : (P.project a v).Live
  · exact l
  have z := w.projects
  rw [inert_last l (by omega : 0 < 1)] at z
  have := w.pos;omega

end Deck
end BM.Table
