import HardyGM.WidthBill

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

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

namespace Lane
variable {w : Lane}

/-- An inner lane pays for an arbitrary run of local operations using
    one step of the ambient lane. We carry their startup costs explicitly. -/
def inner (w : Lane) (i k : ℕ) : Lane := ⟨w.step i,w.largeAt i,k⟩

def fund (w : Lane) (c i k : ℕ) := c+i+(w.top-k)

theorem fund_ge (w : Lane) (c i k : ℕ) : c ≤ w.fund c i k := by
  unfold fund
  omega

theorem inner_setup (w : Lane) (c i n : ℕ) (l : k ≤ w.top) :
    (w.inner i k).setup (w.fund c i k) n = w.setup c (i+n) := by
  unfold setup fund
  apply congrArg (fun a : ℕ => a^2)
  change c+i+(w.top-k)+k+32+n = _
  omega

theorem shown_exact (v : Shown P M w.start c) (big : w.top+3 ≤ c) (i : ℕ) :
    Shown P M (w.step i) (c+i) := by
  induction i with
  | zero => exact v
  | succ i h =>
    refine ⟨fun s => (h.ctrl s).add (Hull.cardinal (Ω_pos _) _),fun s => ?_⟩
    exact (h.short s).add (Short.cardinal (by omega))

theorem inner_seen (v : Shown P M w.start c) (big : w.top+3 ≤ c) (i k : ℕ) :
    Shown P M (w.inner i k).start (w.fund c i k) :=
  (shown_exact v big i).raise (Nat.le_add_right ..)

theorem openAt (l : k ≤ w.top) (h : Posted w c D R M i f) :
    Posted (w.inner i k) (w.fund c i k) D R M 0 f := by
  unfold Posted Billing
  rw [inner_setup _ _ _ _ l]
  exact h

theorem inner_le (l : k < w.top) (i : ℕ) :
    (w.inner i k).start + κo ((w.inner i k).top+4) ≤ w.step (i+1) := by
  refine add_le_add_right ?_ _
  rcases (show k+4 ≤ w.top+3 by omega).eq_or_lt with e|e
  · exact le_of_eq (congrArg (fun n : ℕ => κo n) e)
  exact (level_lt e).le

theorem closeAt (l : k < w.top) (e : 0 < n)
    (h : Priced D R ((w.inner i k).start + κo ((w.inner i k).top+4)) M
      ((w.inner i k).setup (w.fund c i k) n) f) :
    Posted w c D R M (i+n) f := by
  rw [inner_setup _ _ _ _ l.le] at h
  exact h.enlarge ((inner_le l i).trans (w.monotone (by omega))) le_rfl

end Lane
#print axioms Lane.openAt
#print axioms Lane.closeAt
end
end SCG.Hardy
