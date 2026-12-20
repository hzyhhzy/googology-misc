import BMPrepare
/-! Tables agreeing strictly before the last column. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k : Nat} {P Q A B C G : Table h}

structure Common (P Q : Table h) : Prop where
  len : P.n = Q.n
  past : ∀ ⦃i⦄, i < P.n → ∀ r, P.p i r = Q.p i r

namespace Common

theorem refl (P : Table h) : Common P P := ⟨rfl,fun _ _ _ => rfl⟩

theorem flip (d : Common P Q) : Common Q P := by
  refine ⟨d.len.symm,?_⟩
  intro i hi r
  exact (d.past (by rw [d.len]; exact hi) _).symm

theorem trans (d : Common A B) (e : Common B C) : Common A C :=
  ⟨d.len.trans e.len,fun _ hi r => (d.past hi _).trans (e.past (by rw [←d.len];exact hi) r)⟩

theorem prefixEq (d : Common P Q) (hi : i < P.n) : P.take i = Q.take i :=
  take_same _ (Nat.le_of_lt hi) (by rw [←d.len];omega)
    (fun _ hj => d.past (Nat.lt_of_le_of_lt hj hi))

theorem drop (d : Common P Q) : P.drop = Q.drop := by
  unfold Table.drop
  rw [←d.len]
  by_cases he : P.n = 0
  · exact Table.ext (by simp [d.len]) (by intro i hi hu;rw [take_n,he] at hu;omega)
  exact d.prefixEq (by omega)

theorem path (d : Common P Q) (hx : x < P.n) (c : Chain P r x y) : Chain Q r x y :=
  c.same fun _ _ hi => (d.past (Nat.lt_of_le_of_lt hi hx) _).symm

theorem eq (d : Common P Q) (e : ∀ r, 0 < r → P.p P.n r = Q.p Q.n r) : P = Q := by
  apply Table.ext d.len
  intro i _ hi r hr _
  rcases Nat.eq_or_lt_of_le hi with h|h
  · rw [h,e r hr,d.len]
  exact d.past h _

theorem from_drop (len : P.n = Q.n) (dr : P.drop = Q.drop) : Common P Q := by
  refine ⟨len,?_⟩
  intro i hi r
  rw [←drop_p hi,dr,drop_p (by omega : i < Q.n)]

end Common

theorem Fall.common (d : Fall P Q) : Common P Q := .from_drop d.size.symm d.drop.symm

theorem Fall.eq_or_lower (d : Fall P Q) : P = Q ∨ P.Live ∧ Fall P.lower Q := by
  cases d with
  | refl => exact .inl rfl
  | step l d => exact .inr ⟨l,d⟩

theorem Fall.live (d : Fall P Q) (l : Q.Live) : P.Live := by
  rcases d.eq_or_lower with rfl|⟨v,_⟩
  · exact l
  exact v

theorem Fall.plain (d : Fall P Q) (hP : P.Ordinary) : Q.Ordinary := hP.desc d.desc

theorem Fall.comp (d : Fall P A) (e : Fall P B) : Fall A B ∨ Fall B A := by
  induction d with
  | refl => exact .inl e
  | step l d ih =>
    rcases e.eq_or_lower with rfl|⟨_,e⟩
    · exact .inr (.step l d)
    exact ih e

theorem Fall.last (d : Fall P Q) : P = Q ∨ ∃ U, Fall P U ∧ U.Live ∧ U.lower = Q := by
  induction d with
  | refl => exact .inl rfl
  | @step P Q l d ih =>
    rcases ih with rfl|⟨U,hU,hl,hq⟩
    · exact .inr ⟨P,.refl _,l,rfl⟩
    exact .inr ⟨U,.step l hU,hl,hq⟩

theorem Live.lower_low (l : P.Live) (hr : r < P.top) :
    P.lower.p P.lower.n r = P.p P.n r := by
  rw [l.lower_n,l.lower_last,seam,if_pos hr]

theorem Live.lower_high (l : P.Live) (hr : P.top ≤ r) :
    P.lower.p P.lower.n r = P.p P.root r := by
  rw [l.lower_n,l.lower_last,seam,if_neg (Nat.not_lt.mpr hr)]

theorem Live.lower_parent (l : P.Live) (hr : r < P.top) :
    P.lower.p P.n r = P.p P.n r := by rw [l.lower_last,seam,if_pos hr]

theorem Live.lower_inherit (l : P.Live) (hr : P.top ≤ r) :
    P.lower.p P.n r = P.p P.root r := by
  rw [l.lower_last,seam,if_neg (Nat.not_lt.mpr hr)]

theorem Live.lower_first (l : P.Live) : Chain P 1 (P.p P.n 1) (P.lower.p P.lower.n 1) := by
  by_cases e : 1 < P.top
  · rw [l.lower_low e]; exact .refl _
  have ht : P.top = 1 := by unfold Live at l;omega
  rw [l.lower_high (Nat.le_of_not_gt e)]
  have eq := l.root_eq
  rw [ht] at eq
  rw [←eq]
  exact .one _ _ _

theorem Fall.first (d : Fall P Q) (hn : 0 < P.n) :
    Chain P 1 (P.p P.n 1) (Q.p Q.n 1) := by
  induction d with
  | refl => exact .refl _
  | @step U _ l _ ih =>
    have e := ih (by rw [l.lower_n];exact hn)
    exact l.lower_first.trans ((Fall.lower l).common.flip.path
      (U.lower.lt (by rw [l.lower_n];exact hn) _) e)

theorem Live.slide_pump (l : G.Live) (m : G.Marked) (k : Nat) :
    Slide G (G.pump k) G.root (k*G.w) G.top := by
  refine ⟨l.pos,Nat.le_of_lt l.lt,l.pump_n _,?_,?_,?_,?_⟩
  · intro i r h
    exact Table.pump_old (by have := l.lt;omega) _ _
  · intro r hr; exact l.pump_head _ _ hr
  · intro r hr; exact l.pump_ret m hr k
  intro i hi hj r;exact l.pump_copy hi hj _ _

end BM.Table
