import GM.Uniform

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

def Family.bottom (D : Family P A) : Family P (WithBot A) where
  on s z := ∀ x : A, ↑x = z → D.on s x
  grow e h a g := D.grow e (h a g)

namespace Meter

variable [Preorder A] {w : List (WithBot A)} {v : WithBot A}

def strip : List (WithBot A) → List A
  | [] => []
  | none::w => strip w
  | (some x)::w => x :: strip w

omit [Preorder A] in
theorem mem_strip (m : x ∈ strip w) : ↑x ∈ w := by
  induction w with
  | nil => simp [strip] at m
  | cons v w ih =>
    cases v with
    | bot => exact List.mem_cons_of_mem _ (ih m)
    | coe y =>
      rcases List.mem_cons.mp m with rfl|h
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih h)

theorem read (u : Live D.bottom (· ≤ ·) s w) : Live D (· ≤ ·) s (strip w) := by
  induction w with
  | nil => exact .nil _
  | cons v w ih =>
    cases v with
    | bot => exact ih u.tail
    | coe x =>
      exact (ih u.tail).cons (u.all _ (List.mem_cons_self ..) x rfl)
        (fun _ h g => u.bad.2 _ (mem_strip h) (WithBot.coe_le_coe.mpr g))

def down (g : Meter D (· ≤ ·) a) : Gauge D.bottom (· ≤ ·) Λ where
  val s l := if ⊥ ∈ l then 0 else 1 + g.rank.val s (strip l)
  bound h := by
    split
    · exact Ω_pos _
    exact Ω_principal _ (one_lt_k _) (g.rank.bound (read h))
  ctrl h := by
    split
    · exact Hull.zero
    exact (Hull.one (Ω_pos _)).add (g.rank.ctrl (read h))
  mono e h := by
    split
    · exact le_rfl
    exact add_le_add_right (g.rank.mono e (read h)) _
  step := by
    intro s z l h
    have k : (⊥ : WithBot A) ∉ l := fun m => h.bad.2 _ m bot_le
    cases z with
    | bot =>
      rw [ite_eq_left (List.mem_cons_self ..),ite_eq_right k]
      exact zero_lt_one.trans_le le_self_add
    | coe x =>
      have d : (⊥ : WithBot A) ∉ (x : WithBot A)::l := by simp [k]
      rw [ite_eq_right d,ite_eq_right k]
      exact add_lt_add_right (g.rank.step (read h)) _

/-- With a bottom added to a nontrivial additively principal capacity,
the capacity is unchanged. -/
def bottom (g : Meter D (· ≤ ·) a) (p : Principal a) (d : 1 < a) :
    Meter D.bottom (· ≤ ·) a where
  rank := g.down
  cap s := by
    change (if (⊥ : WithBot A) ∈ [] then 0 else 1 + g.rank.val s []) ≤ a
    rw [ite_eq_right (List.not_mem_nil)]
    exact (add_le_add_right (g.cap s) _).trans (p.add_eq_right d).le
  ctrl := g.ctrl

#print axioms bottom
end Meter

end
end SCG.Upper
