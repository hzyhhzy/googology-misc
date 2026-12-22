import SCGCopyHigh

namespace SCG
open YesMetaZFC.BMS
namespace Raw

theorem digit_trim (A : BMSArray) (i j : ℕ) :
    (entry? (trimZeroRows A) i j).getD 0 = (entry? A i j).getD 0 := by
  rcases lt_or_ge j (trimHeight A) with l | l
  · rw [entry?_trimZeroRows_of_lt _ _ _ l]
  rw [entry?_trimZeroRows_eq_none_of_le _ _ _ l]
  cases h : entry? A i j with
  | none => rfl
  | some u =>
    have e : u = 0 := by
      by_contra r
      exact l.not_gt (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero h r)
    rw [e]
    rfl

theorem pack_inj : Function.Injective pack := by
  intro A B h
  have l : A.length = B.length := by rw [← length_pack,h,length_pack]
  apply List.ext_getElem l
  intro i m n
  have a (j) : (entry? (rows A) i j).getD 0 = (entry? (rows B) i j).getD 0 := by
    rw [← digit_trim,← digit_trim (rows B)]
    exact congrArg (fun t => (entry? t i j).getD 0) h
  have d := a 0
  have q := a 1
  have t := a 2
  rw [row_d m,row_d n] at d
  rw [row_q m,row_q n] at q
  rw [row_t m,row_t n] at t
  rw [← cell_eq m,← cell_eq n]
  have e : ∀ u v : Col, u.d = v.d → u.q = v.q → u.t = v.t → u = v := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; exact fun a b c => ⟨a,b,c⟩
  exact e _ _ d q t

end Raw

namespace F
variable {i j : Idx} {a b t u x y : F} {d m : ℕ} {A B : Word}

theorem tag_inj (h : tag d m i = tag d m j) : i = j := by
  cases i using WithTop.recTopCoe <;>
    cases j using WithTop.recTopCoe <;> simp_all

def TailDepth (d : ℕ) (A : Word) := ∀ c C, A = c :: C → c.d < d

theorem TailDepth.more (h : TailDepth d A) (t : F) (m : ℕ) :
    TailDepth (d+1) (word d m t ++ A) := by
  intro c C e
  cases t with
  | nil => exact Nat.lt_succ_of_lt (h _ _ e)
  | node i a t =>
    rw [word_node,List.cons_append] at e
    cases e
    exact Nat.lt_succ_self _

theorem parse (p : TailDepth d A) (q : TailDepth d B)
    (h : word d m x ++ A = word d m y ++ B) : x = y ∧ A = B := by
  induction x generalizing m d A y B with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,h⟩
    | node j b u =>
      rw [word_nil,List.nil_append,word_node,List.cons_append] at h
      exact (lt_irrefl d (p _ _ h)).elim
  | node i a t ih it =>
    cases y with
    | nil =>
      rw [word_node,List.cons_append,word_nil,List.nil_append] at h
      exact (lt_irrefl d (q _ _ h.symm)).elim
    | node j b u =>
      simp only [word_node,List.cons_append,List.append_assoc,List.cons.injEq] at h
      obtain rfl := tag_inj h.1
      obtain ⟨rfl,k⟩ := ih (p.more t m) (q.more u m) h.2
      obtain ⟨rfl,rfl⟩ := it p q k
      exact ⟨rfl,rfl⟩

theorem rawWord_inj : Function.Injective rawWord := by
  intro x y h
  have p : TailDepth 0 [] := by intro c C e; contradiction
  exact (parse (x := x) (y := y) (m := 0) p p (by simpa using Raw.pack_inj h)).1

#print axioms rawWord_inj
end F
end SCG
