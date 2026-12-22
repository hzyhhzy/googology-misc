import SCGGenerate

namespace SCG.Buchholz
open Ordinal Order
open scoped Ordinal Cardinal

noncomputable section

variable {i j : Idx} {p q : ℕ} {α β x y z : O}

def subscript (i : Idx) : O :=
  WithTop.recTopCoe (C := fun _ => O) ω (fun n : ℕ => n) i

def κ (i : Idx) : Cardinal.{0} := Cardinal.aleph (subscript i)
def Ω (i : Idx) : O := if i = ↑(0 : ℕ) then 1 else (κ i).ord

abbrev Λ : O := Ω ⊤
abbrev Ω₃ : O := Ω ↑(3 : ℕ)

theorem subscript_strict : StrictMono subscript := by
  intro i j h
  cases j using WithTop.recTopCoe with
  | top =>
    cases i using WithTop.recTopCoe with
    | top => exact (lt_irrefl _ h).elim
    | coe p => exact natCast_lt_omega0 p
  | coe q =>
    cases i using WithTop.recTopCoe with
    | top => exact (not_top_lt h).elim
    | coe p =>
      change (p : O) < q
      exact Nat.cast_lt.mpr (WithTop.coe_lt_coe.mp h)

theorem κ_strict : StrictMono κ := Cardinal.aleph.strictMono.comp subscript_strict
theorem κ_infinite (i : Idx) : ℵ₀ ≤ κ i := Cardinal.aleph0_le_aleph _

@[simp] theorem Ω_zero : Ω ↑(0 : ℕ) = 1 := if_pos rfl
theorem Ω_ne (h : i ≠ ↑(0 : ℕ)) : Ω i = (κ i).ord := if_neg h
theorem Ω_ne_of_lt (h : i < j) : Ω j = (κ j).ord := by
  apply Ω_ne
  rintro rfl
  cases i using WithTop.recTopCoe with
  | top => exact not_top_lt h
  | coe p => exact Nat.not_lt_zero _ (WithTop.coe_lt_coe.mp h)

theorem Ω_pos (i : Idx) : 0 < Ω i := by
  by_cases e : i = ↑(0 : ℕ)
  · subst i
    rw [Ω_zero]
    exact zero_lt_one
  rw [Ω_ne e]
  exact omega0_pos.trans_le (Cardinal.ord_aleph0.symm.le.trans (Cardinal.ord_le_ord.mpr (κ_infinite _)))

theorem Ω_size (i : Idx) : (Ω i).card ≤ κ i := by
  by_cases e : i = ↑(0 : ℕ)
  · rw [e,Ω_zero]
    exact (card_lt_aleph0.mpr one_lt_omega0).le.trans (κ_infinite _)
  rw [Ω_ne e,Cardinal.card_ord]

abbrev Principal : O → Prop := IsPrincipal (· + ·)

theorem Ω_principal (i : Idx) : Principal (Ω i) := by
  by_cases e : i = ↑(0 : ℕ)
  · rw [e,Ω_zero]
    exact isPrincipal_add_one
  rw [Ω_ne e]
  exact isPrincipal_add_ord (κ_infinite _)

/-- The closures for every index at once, by recursion on the argument. -/
def C (α : O) : Idx → O → Prop :=
  fun i => Generated (Ω i) (α := α) (fun β _ => C β)
termination_by α

def psi (i : Idx) (α : O) : O := gap (C α i)

theorem c_eq : C α i = Generated (Ω i) (α := α) (fun β _ => C β) := by rw [C]

theorem C.base (l : x < Ω i) : C α i x := by rw [c_eq]; exact .atom l
theorem C.add (h : C α i x) (g : C α i y) : C α i (x+y) := by
  rw [c_eq] at h g ⊢
  exact .add h g

theorem C.collapse (l : x < α) (h : C α i x) (r : C x j x) : C α i (psi j x) := by
  rw [c_eq] at h ⊢
  exact .psi j l h r

@[elab_as_elim] theorem C.recCases {P : O → Prop} (h : C α i x)
    (base : ∀ x, x < Ω i → P x)
    (add : ∀ x y, C α i x → C α i y → P x → P y → P (x+y))
    (collapse : ∀ j x, x < α → C α i x → C x j x → P x → P (psi j x)) : P x := by
  rw [c_eq] at h
  induction h with
  | atom g => exact base _ g
  | add a b u v => exact add _ _ (c_eq.symm ▸ a) (c_eq.symm ▸ b) u v
  | psi j g a r u => exact collapse j _ g (c_eq.symm ▸ a) r u

theorem C.mono (h : C α i x) (l : α ≤ β) : C β i x := by
  exact C.recCases (P := C β i) h (fun _ g => .base g)
    (fun _ _ _ _ u v => .add u v) (fun _ _ g _ r u => .collapse (g.trans_le l) u r)

theorem c_omits (i : Idx) (α : O) : ∃ x < (succ (κ i)).ord, ¬ C α i x := by
  rw [c_eq]
  exact missing _ _ (κ_infinite _) (Ω_size _)

theorem psi_not_mem (i : Idx) (α : O) : ¬ C α i (psi i α) := by
  obtain ⟨x,_,h⟩ := c_omits i α
  exact csInf_mem (s := {y | ¬ C α i y}) ⟨x,h⟩

theorem psi_le (h : ¬ C α i x) : psi i α ≤ x :=
  csInf_le' (s := {y | ¬ C α i y}) h

theorem C.of_lt (l : x < psi i α) : C α i x := by
  by_contra h
  exact l.not_ge (psi_le h)

theorem le_psi (i : Idx) (α : O) : Ω i ≤ psi i α :=
  le_of_not_gt fun g => psi_not_mem i α (.base g)

theorem psi_lt (i : Idx) (α : O) : psi i α < (succ (κ i)).ord := by
  obtain ⟨x,l,h⟩ := c_omits i α
  exact (psi_le h).trans_lt l

theorem psi_lt_Ω (h : i < j) (α : O) : psi i α < Ω j := by
  rw [Ω_ne_of_lt h]
  exact (psi_lt _ _).trans_le (Cardinal.ord_le_ord.mpr (succ_le_iff.mpr (κ_strict h)))

theorem psi_pos (i : Idx) (α : O) : 0 < psi i α := (Ω_pos i).trans_le (le_psi _ _)

theorem psi_principal (i : Idx) (α : O) : Principal (psi i α) := by
  apply isPrincipal_add_iff_add_lt_ne_self.mpr
  rintro b hb c hc e
  exact psi_not_mem _ _ (e ▸ (C.of_lt hb).add (C.of_lt hc))

theorem psi_mono (i : Idx) : Monotone (psi i) := by
  intro a b h
  exact le_of_not_gt fun l => psi_not_mem i b ((C.of_lt l).mono h)

theorem psi_strict (h : C α i α) (l : α < β) : psi i α < psi i β := by
  apply lt_of_le_of_ne (psi_mono i l.le)
  intro e
  exact psi_not_mem i β (e ▸ C.collapse l (h.mono l.le) h)

theorem psi_level (l : i < j) (x y : O) : psi i x < psi j y :=
  (psi_lt_Ω l x).trans_le (le_psi _ _)

theorem psi_unique (h : C x i x) (g : C y j y) (e : psi i x = psi j y) :
    i = j ∧ x = y := by
  rcases lt_trichotomy i j with l|rfl|l
  · exact ((psi_level l x y).ne e).elim
  · refine ⟨rfl,?_⟩
    rcases lt_trichotomy x y with l|rfl|l
    · exact ((psi_strict h l).ne e).elim
    · rfl
    exact ((psi_strict g l).ne e.symm).elim
  exact ((psi_level l y x).ne e.symm).elim

theorem C.lt_at_zero (h : C 0 i x) : x < Ω i := by
  exact C.recCases (P := fun z => z < Ω i) h (fun _ g => g)
    (fun _ _ _ _ a b => Ω_principal _ a b) (fun _ _ g => (not_lt_of_ge zero_le g).elim)

@[simp] theorem psi_zero (i : Idx) : psi i 0 = Ω i :=
  le_antisymm (psi_le fun h => (lt_irrefl _) h.lt_at_zero) (le_psi i 0)

#print axioms psi_strict
#print axioms psi_level
end
end SCG.Buchholz
