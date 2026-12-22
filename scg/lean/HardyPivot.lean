import HardyTier

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {w : A → ℕ} {C : ℕ → ℕ}

/-- In the forward direction, every fresh element must set a strict size record. -/
def Records (R : A → A → Prop) (w : A → ℕ) (x y : A) :=
  R x y ∨ w y ≤ w x

/-- Any bad list confined to the size ball n has at most C n entries. -/
def BallBound (R : A → A → Prop) (w : A → ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ n l, Bad R l → (∀ x ∈ l, w x ≤ n) → l.length ≤ C n

theorem card_bad [Fintype B] (h : Bad R l) (u : ∀ x ∈ l, w x ≤ n)
    (f : ∀ x, w x ≤ n → B)
    (r : ∀ x y hx hy, f x hx = f y hy → R x y) : l.length ≤ Fintype.card B := by
  suffices s : ∃ m : List B, m.length = l.length ∧ m.Nodup ∧
      ∀ b ∈ m, ∃ x, ∃ hx : x ∈ l, b = f x (u x hx) by
    obtain ⟨m,he,hn,-⟩ := s
    exact he ▸ hn.length_le_card
  induction l with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons x l ih =>
    have v := u x List.mem_cons_self
    obtain ⟨m,he,hn,hm⟩ := ih h.1 (fun z hz => u z (List.mem_cons_of_mem _ hz))
    refine ⟨f x v :: m, by simp [he], List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
    · intro k
      obtain ⟨y,hy,ey⟩ := hm _ k
      exact h.2 y hy (r _ _ _ _ ey.symm)
    · intro b hb
      rcases List.mem_cons.mp hb with hv|hv
      · exact ⟨x,List.mem_cons_self,hv⟩
      obtain ⟨y,hy,h'⟩ := hm _ hv
      exact ⟨y,List.mem_cons_of_mem _ hy,h'⟩

/-- The finite counter for the skipped elements is placed in one fee interval. -/
def pivot (j : ℕ) (γ a : O) (k : ℕ) := ψ j (γ+1+bill j a (k+1))

theorem pivot_scale (h : Hull γ (P.names s) a) (r : a < κo (j+1))
    (b : Λ ≤ γ) (v : Hull Λ ∅ γ) :
    Scale γ j (P.names s) (γ+1) a := by
  refine (Window.initial b v).scaled (h.mono le_rfl ?_)
    (r.trans (level_lt (Nat.lt_succ_self _)))
  exact fun _ e => ⟨(P.small e).trans_le (le_psi _ _),Hull.name e⟩

theorem pivot_lower {X : Set O} (h : Scale γ j X (γ+1) b) (r : b < a) (m n : ℕ) :
    pivot j γ b m < pivot j γ a n := by
  have l : γ+1+extra j b ≤ γ+1+bill j a n+1+extra j b :=
    add_le_add_left (le_self_add.trans le_self_add) _
  exact (h.item (m+1)).trans
    (h.finish.strict (l.trans_lt (Scale.next_lt r n)))

theorem pivot_smaller {m' : ℕ} {X : Set O} (h : Scale γ j X (γ+1) a) (r : m' < n) :
    pivot j γ a m' < pivot j γ a n :=
  (h.entry _).strict (add_lt_add_right (bill_mono _ _ (Nat.succ_lt_succ r)) _)

end
end SCG.Hardy
