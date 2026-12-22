import SCGParts

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Parts
variable {T : Parts D R} {v w : List (A × O)}

/-- A rank witness for a list of parts. One can use any earlier occurrence and
any sublist whose rank is below that occurrence's cap. -/
inductive Credit (D : Family P A) (R : A → A → Prop) (γ : O) (s : P.Pt) (l : List A) :
    List (A × O) → O → Prop
  | old {p : A × O} {v : List (A × O)} {a : O} :
      Credit D R γ s l v a → Credit D R γ s l (p::v) a
  | now {v : List (A × O)} {x : A} {b z : O} {m : List A} :
      (∀ y ∈ m, y ∈ l) → z < b → Small D R (fee γ j) s (m ++ raw v) z →
      Credit D R γ s l ((x,b)::v) (spent v + z)

namespace Credit

theorem fit (h : Credit D R γ s l v a) : a < spent v := by
  induction h with
  | @old p _ _ _ ih =>
    obtain ⟨_,_⟩ := p
    exact ih.trans_le le_self_add
  | now _ h _ => exact add_lt_add_right h _

theorem ctrl (h : Credit D R γ s l v a) (c : T.Caps γ s t v) :
    Hull (fee γ j) (P.names s) a := by
  induction h with
  | @old p _ _ _ ih =>
    obtain ⟨_,_⟩ := p
    exact ih c.tail
  | now _ _ e => exact c.tail.total.2.add e.ctrl

theorem grow (h : Credit D R γ s l v a) (e : P.ext s s') :
    Credit D R γ s' l v a := by
  induction h with
  | old _ g => exact .old g
  | now p b h => exact .now p b (h.grow e)

theorem extend (h : Credit D R γ s l v a) (w : List (A × O)) :
    Credit D R γ s l (w ++ v) a := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact .old ih

theorem start (c : T.Caps γ s t v) (e : T.seen v y) (p : y ∈ l) :
    ∃ a, Credit D R γ s l v a := by
  induction v with
  | nil => obtain ⟨x,h,_⟩ := e; cases h
  | cons q v ih =>
    obtain ⟨x,b⟩ := q
    rcases seen_cons.mp e with k|k
    · obtain ⟨z,d,h⟩ := c.2.2 y k
      exact ⟨_,.now (m := [y]) (by simpa using p) d h⟩
    obtain ⟨a,g⟩ := ih c.tail k
    exact ⟨a,.old g⟩

theorem step (h : Credit D R γ s l v a) (c : T.Caps γ s t v) (g : Bad R (raw v))
    (e : T.Allow v y) (d : D.on s y) (f : Fresh R l y) :
    ∃ b < a, Credit D R γ s (y::l) v b := by
  induction h with
  | @old p _ _ _ ih =>
    obtain ⟨_,_⟩ := p
    obtain ⟨b,u,k⟩ := ih c.tail g.1 (e.tail g)
    exact ⟨b,u,.old k⟩
  | @now v x b z m u b' h =>
    rcases e.tail g with k|k
    · obtain ⟨a,p⟩ := start (l := y::l) c.tail k (by simp)
      exact ⟨a,p.fit.trans_le le_self_add,.old p⟩
    have hm : Fresh R m y := fun _ i => f _ (u _ i)
    obtain ⟨b'',r,w⟩ := h.step (P.refl _) d (hm.append k)
    refine ⟨_,add_lt_add_right r _,.now (m := y::m) ?_ (r.trans b') w⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|q
    · simp
    exact List.mem_cons_of_mem _ (u _ q)

#print axioms step
end Credit

end Parts

end
end SCG.Upper
