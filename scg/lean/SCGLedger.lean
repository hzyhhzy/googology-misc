import SCGHull

namespace SCG.Buchholz
open Ordinal
open scoped Classical Ordinal
noncomputable section
variable {a b t u x y z γ δ θ : O} {j k : ℕ} {i l : Idx} {X Y : Set O}

abbrev fee (γ : O) (j : ℕ) := γ + κo (j+3)

structure Window (γ : O) (j : ℕ) (X : Set O) (t : O) : Prop where
  large : Λ ≤ γ
  past : γ < t
  below : t < fee γ j
  self : C t ↑j t
  ctrl : Hull (fee γ j) X t

structure Scale (γ : O) (j : ℕ) (X : Set O) (t a : O) : Prop extends Window γ j X t where
  small : a < κo (j+2)
  actual : C t ↑j a
  name : Hull (fee γ j) X a

theorem one_lt_k (j : ℕ) : 1 < κo (j+1) :=
  Ω_zero ▸ level_lt (show 0 < j+1 by omega)

theorem Window.initial (l : Λ ≤ γ) (c : Hull Λ ∅ γ) : Window γ j X (γ+1) := by
  have p := (Ω_pos _).trans_le l
  have u : γ < γ+1 := Order.lt_succ _
  have d : Λ ≤ fee γ j := l.trans le_self_add
  exact ⟨l,u,add_lt_add_right (one_lt_k (j+2)) _,
    (c _ _ (l.trans_lt u) (by simp)).add (C.one (p.trans u)),
    (c.mono d (Set.empty_subset _)).add (Hull.one ((Ω_pos _).trans_le d))⟩

namespace Window

theorem pos (w : Window γ j X t) : 0 < t := (Ω_pos _).trans_le (w.large.trans w.past.le)

theorem reserve (w : Window γ j X t) (l : x < κo (j+3)) : t+x < fee γ j := by
  obtain ⟨y,rfl⟩ := exists_add_of_le w.past.le
  have b := (add_lt_add_iff_left γ).mp w.below
  rw [add_assoc]
  exact add_lt_add_right (Ω_principal _ b l) _

theorem move (w : Window γ j X t) (l : x < κo (j+3)) (u : C t ↑j x)
    (c : Hull (fee γ j) X x) : Window γ j X (t+x) :=
  ⟨w.large,w.past.trans_le le_self_add,w.reserve l,(w.self.add u).mono le_self_add,w.ctrl.add c⟩

theorem succ (w : Window γ j X t) : Window γ j X (t+1) :=
  w.move (one_lt_k (j+2)) (C.one w.pos) (Hull.one (w.pos.trans w.below))

theorem widen (w : Window γ j X t) (h : X ⊆ Y) : Window γ j Y t :=
  {w with ctrl := w.ctrl.mono le_rfl h}

theorem bound (w : Window γ j X t) : Hull (fee γ j) X (ψ j t) :=
  w.ctrl.psi w.below.le w.self

theorem strict (w : Window γ j X t) (h : t < u) : ψ j t < ψ j u :=
  psi_strict w.self h

def names (γ : O) (j : ℕ) (X : Set O) (t : O) : Set O :=
  {a | a < ψ j t ∧ Hull (fee γ j) X a}

theorem scaled (w : Window γ j X t) (g : Hull γ (names γ j X t) a) (h : a < κo (j+2)) :
    Scale γ j X t a :=
  ⟨w,h,g _ _ w.past (fun u => C.of_lt u.1),g.rebase le_self_add (fun _ u => u.2)⟩

end Window

def extra (j : ℕ) (a : O) := ψ (j+2) (a+1)

def bill (j : ℕ) (a : O) : ℕ → O
  | 0 => 0
  | n+1 => bill j a n + 1 + ψ (j+2) a + 1

theorem extra_strict (h : a < κo (j+2)) : ψ (j+2) a < extra j a :=
  psi_strict (C.base h) (Order.lt_succ _)

theorem bill_lt (h : a < κo (j+2)) (n : ℕ) : bill j a n < extra j a := by
  have l := extra_strict h
  have u := (one_lt_k (j+1)).trans_le (le_psi _ a) |>.trans l
  have p : Principal (extra j a) := psi_principal _ _
  induction n with
  | zero => exact psi_pos _ _
  | succ n ih => exact p (p (p ih u) l) u

theorem bill_mono (j : ℕ) (a : O) : StrictMono (bill j a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (show bill j a n < bill j a n + 1 from Order.lt_succ _).trans_le
    (le_self_add.trans le_self_add)

end
end SCG.Buchholz
