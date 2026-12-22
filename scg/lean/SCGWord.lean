import SCGPlan
import SCGAnchor

namespace SCG
open Raw

def Col.addDepth (s : ℕ) (c : Col) : Col := ⟨c.d+s,c.q,c.t⟩

def shiftDepth (s : ℕ) (w : Word) : Word := w.map (Col.addDepth s)

@[simp] theorem shiftDepth_nil (s : ℕ) : shiftDepth s [] = [] := rfl
@[simp] theorem shiftDepth_cons (s : ℕ) (c : Col) (w : Word) :
    shiftDepth s (c :: w) = c.addDepth s :: shiftDepth s w := rfl
@[simp] theorem shiftDepth_append (s : ℕ) (u v : Word) :
    shiftDepth s (u ++ v) = shiftDepth s u ++ shiftDepth s v := List.map_append

namespace F
variable {i j : Idx} {p q n s d m : ℕ} {a b t x y : F} {P Q : Path}

def tag (d m : ℕ) (i : Idx) : Col :=
  ⟨d, i.untopD m, if i = ⊤ then 1 else 0⟩

def childCap (m : ℕ) (i : Idx) : ℕ := i.untopD m + 1

@[simp] theorem tag_coe : tag d m ↑p = ⟨d,p,0⟩ := by simp [tag]
@[simp] theorem tag_top : tag d m ⊤ = ⟨d,m,1⟩ := by simp [tag]
@[simp] theorem childCap_coe : childCap m ↑p = p+1 := rfl
@[simp] theorem childCap_top : childCap m ⊤ = m+1 := rfl

def word (d m : ℕ) : F → Word
  | nil => []
  | node i a t => tag d m i :: (word (d+1) (childCap m i) a ++ word d m t)

@[simp] theorem word_nil : word d m nil = [] := rfl
theorem word_node : word d m (node i a t) =
    tag d m i :: (word (d+1) (childCap m i) a ++ word d m t) := rfl
theorem word_one : word d m (one i a) = tag d m i :: word (d+1) (childCap m i) a := by
  simp [word]
theorem word_leaf : word d m (leaf p) = [⟨d,p,0⟩] := by rw [leaf,word_one,tag_coe,word_nil]
theorem word_mark : word d m mark = [⟨d,m,1⟩] := by rw [mark,word_one,tag_top,word_nil]
@[simp] theorem word_cat : word d m (a ++ t) = word d m a ++ word d m t := by
  induction a <;> simp_all [word_node,List.append_assoc]
@[simp] theorem word_count : (word d m x).length = x.count := by
  induction x generalizing d m with
  | nil => rfl
  | node i a t ia it => simp [word_node,ia,it]

theorem deep_word (d m : ℕ) (a : F) : Deep d (word d m a) := by
  induction a generalizing d m with
  | nil => exact deep_nil
  | node i b t ib it =>
    exact Deep.cons le_rfl (((ib _ _).mono (Nat.le_succ _)).cat (it _ _))

theorem word_of_lo (h : Lo ⊤ a) (d m n : ℕ) : word d m a = word d n a := by
  induction a with
  | nil => rfl
  | node i b t _ ih =>
    cases i using WithTop.recTopCoe with
    | top => exact (lt_irrefl _ h.1).elim
    | coe p => rw [word_node,word_node,tag_coe,tag_coe,childCap_coe,childCap_coe,ih h.2]

theorem shift_word (s d m : ℕ) (a : F) : shiftDepth s (word d m a) = word (d+s) m a := by
  induction a generalizing d m with
  | nil => rfl
  | node i a t ia it =>
    rw [word_node,shiftDepth_cons,shiftDepth_append,word_node,ia,it,
      show d+1+s = d+s+1 by omega]
    rfl

def Path.text (d m : ℕ) : Path → Word
  | .hole => []
  | .skip i a P => word d m (one i a) ++ P.text d m
  | .enter i P => tag d m i :: P.text (d+1) (childCap m i)

def Path.exit (m : ℕ) : Path → ℕ
  | .hole => m
  | .skip _ _ P => P.exit m
  | .enter i P => P.exit (childCap m i)

theorem Path.render (P : Path) (d m : ℕ) (x : F) :
    word d m (P.run x) = P.text d m ++ word (d+P.depth) (P.exit m) x := by
  induction P generalizing d m with
  | hole => simp [text,depth,exit]
  | skip i a P ih =>
    rw [run_skip,word_node,ih,text,depth,exit,word_one,List.cons_append,List.cons_append,List.append_assoc]
  | enter i P ih =>
    rw [run_enter,word_one,ih,text,depth,exit,List.cons_append,
      show d+1+P.depth = d+(P.depth+1) by omega]

theorem Path.shift (P : Path) (s d m : ℕ) :
    shiftDepth s (P.text d m) = P.text (d+s) m := by
  induction P generalizing d m with
  | hole => rfl
  | skip i a P ih => rw [text,text,shiftDepth_append,shift_word,ih]
  | enter i P ih =>
    rw [text,text,shiftDepth_cons,ih,show d+1+s = d+s+1 by omega]
    rfl

theorem Path.deep (P : Path) (d m : ℕ) : Deep d (P.text d m) := by
  induction P generalizing d m with
  | hole => exact deep_nil
  | skip _ _ _ ih => exact (deep_word _ _ _).cat (ih d m)
  | enter i P ih => exact Deep.cons le_rfl ((ih _ _).mono (Nat.le_succ _))

theorem Path.start (P : Path) (d m : ℕ) :
    (P.text d m = [] ∧ d+P.depth = d) ∨
    (P.text d m ≠ [] ∧ (cell (P.text d m) 0).d = d) := by
  cases P with
  | hole => exact .inl ⟨rfl,rfl⟩
  | skip i a P => exact .inr ⟨List.cons_ne_nil _ _,rfl⟩
  | enter i P => exact .inr ⟨List.cons_ne_nil _ _,rfl⟩

theorem Path.ridge (h : P.live ↑p) (d m : ℕ) (l : p ≤ m) :
    Ridge p (d+P.depth) (P.text d m) := by
  induction P generalizing d m with
  | hole => intro i u; exact (Nat.not_lt_zero _ u).elim
  | skip i a P ih =>
    exact Ridge.pass (deep_word _ _ _) (P.start d m) (ih h d m l)
  | enter i P ih =>
    have r : p ≤ i.untopD m := by
      cases i using WithTop.recTopCoe with
      | top => exact l
      | coe q => exact WithTop.coe_le_coe.mp h.1
    rw [text,depth,show d+(P.depth+1) = d+1+P.depth by omega]
    exact Ridge.cons r (ih h.2 _ _ (r.trans (Nat.le_succ _)))

end F
end SCG
