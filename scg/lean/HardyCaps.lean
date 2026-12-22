import HardySized

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
open Upper.Parts
variable {T : Parts D R} {v w : List (A × O)}

/-- Every suffix has a short accumulated cap. Each proper replacement
is equipped with its own continuing, budgeted rank strategy. -/
def Capped (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ)
    (s : P.Pt) (d : ℕ) : List (A × O) → Prop
  | [] => True
  | (x,b)::v => Capped T γ M f s d v ∧ Short d (spent v + b) ∧
      ∀ y, T.part y x → ∃ a < b, Sized D R (fee γ j) M f s (y::raw v) a d

namespace Capped
theorem tail (c : Capped T γ M f s d ((x,b)::v)) : Capped T γ M f s d v := c.1

theorem sum (c : Capped T γ M f s d v) : Short d (spent v) := by
  cases v with
  | nil => exact Short.zero _
  | cons p v =>
    obtain ⟨x,b⟩ := p
    exact c.2.1

theorem change (h : Capped T γ M f s d v) (p : P.ext s s') (q : d ≤ e) :
    Capped T γ M f s' e v := by
  induction v with
  | nil => trivial
  | cons i v ih =>
    obtain ⟨x,b⟩ := i
    refine ⟨ih h.1,h.2.1.more q,?_⟩
    intro z t
    obtain ⟨a,w,u⟩ := h.2.2 z t
    exact ⟨a,w,(u.grow p).more q⟩
end Capped

inductive Paid (D : Family P A) (R : A → A → Prop) (γ : O) (M : P.Pt → ℕ)
    (f : A → ℕ) (s : P.Pt) (l : List A) (d : ℕ) : List (A × O) → O → Prop
  | old {p : A × O} {v : List (A × O)} {a : O} :
      Paid D R γ M f s l d v a → Paid D R γ M f s l d (p::v) a
  | now {v : List (A × O)} {x : A} {b a : O} {m : List A} :
      (∀ y ∈ m, y ∈ l) → a < b → Short d (spent v) →
      Sized D R (fee γ j) M f s (m ++ raw v) a d →
      Paid D R γ M f s l d ((x,b)::v) (spent v + a)

namespace Paid
theorem plain (h : Paid D R γ M f s l d v a) : Credit D R γ s l v a := by
  induction h with
  | old _ ih => exact .old ih
  | now g b _ p => exact .now g b p.plain

theorem size (h : Paid D R γ M f s l d v a) : Short (d+1) a := by
  induction h with
  | old _ ih => exact ih
  | now _ _ e q => exact e.add q.size

theorem change (h : Paid D R γ M f s l d v a) (p : P.ext s s') (q : d ≤ e) :
    Paid D R γ M f s' l e v a := by
  induction h with
  | old _ ih => exact .old ih
  | now g b r u => exact .now g b (r.more q) ((u.grow p).more q)

theorem extend (h : Paid D R γ M f s l d v a) (w : List (A × O)) :
    Paid D R γ M f s l d (w ++ v) a := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact .old ih

theorem start (c : Capped T γ M f s d v) (e : T.seen v y) (p : y ∈ l) :
    ∃ a, Paid D R γ M f s l d v a := by
  induction v with
  | nil => obtain ⟨x,h,_⟩ := e; cases h
  | cons q v ih =>
    obtain ⟨x,b⟩ := q
    rcases seen_cons.mp e with k|k
    · obtain ⟨z,lz,h⟩ := c.2.2 y k
      exact ⟨_,.now (m := [y]) (by simpa using p) lz c.tail.sum h⟩
    obtain ⟨a,g⟩ := ih c.tail k
    exact ⟨a,.old g⟩

theorem step (h : Paid D R γ M f s l d v a) (c : Capped T γ M f s e v)
    (w : T.Caps γ s t v) (b : M s ≤ e) (g : Bad R (raw v))
    (q : T.Allow v y) (u : D.on s y) (r : Fresh R l y) :
    ∃ z < a, Paid D R γ M f s (y::l) (max d e + f y) v z := by
  induction h with
  | @old p _ _ _ ih =>
    obtain ⟨x,z⟩ := p
    obtain ⟨k,i,m⟩ := ih c.tail w.tail g.1 (q.tail g)
    exact ⟨k,i,.old m⟩
  | @now v x b' z m v' s' h p =>
    rcases q.tail g with k|k
    · obtain ⟨a,pa⟩ := start (l := y::l) c.tail k (by simp)
      have t' := pa.plain.fit
      exact ⟨a,t'.trans_le le_self_add,.old (pa.change (P.refl _) (by omega))⟩
    have hm : Fresh R m y := fun _ i => r _ (v' _ i)
    obtain ⟨b'',r',w'⟩ := p.step (P.refl _) u (hm.append k)
    refine ⟨_,add_lt_add_right r' _,.now (m := y::m) ?_ (r'.trans s')
      (h.more (by omega)) (w'.more (by omega))⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|i
    · simp
    exact List.mem_cons_of_mem _ (v' _ i)

end Paid

#print axioms Paid.start
#print axioms Paid.step

end
end SCG.Hardy
