import SCGParity

namespace SCG.Bit
open scoped Classical Fin.CommRing
variable {A B : Type} {x y : A → Bit} {a b c d : List A} {p q : A}
def tot (x : A → Bit) (a : List A) : Bit := (a.map x).sum

def inter (x y : A → Bit) : List A → Bit
  | [] => 0
  | p :: a => x p * tot y a + inter x y a

def dot (x y : A → Bit) (a : List A) : Bit := tot (fun p => x p * y p) a

@[simp] theorem tot_nil (x : A → Bit) : tot x [] = 0 := rfl
@[simp] theorem tot_one (x : A → Bit) (p : A) : tot x [p] = x p := by simp [tot]
@[simp] theorem tot_cons (x : A → Bit) (p : A) (a : List A) :
    tot x (p::a) = x p + tot x a := by simp [tot]
@[simp] theorem tot_cat (x : A → Bit) (a b : List A) :
    tot x (a ++ b) = tot x a + tot x b := by simp [tot]
@[simp] theorem tot_reverse (x : A → Bit) (a : List A) : tot x a.reverse = tot x a :=
  by simp [tot,List.map_reverse]
theorem tot_map (x : A → Bit) (a : List B) (f : B → A) :
    tot x (a.map f) = tot (x ∘ f) a := by simp [tot]

theorem tot_congr (h : ∀ u ∈ a, x u = y u) : tot x a = tot y a := by
  unfold tot
  rw [List.map_congr_left h]

theorem tot_zero (h : ∀ u ∈ a, x u = 0) : tot x a = 0 :=
  (tot_congr (y := fun _ => 0) h).trans (by simp [tot])

theorem inter_cat (x y : A → Bit) (a b : List A) :
    inter x y (a ++ b) = inter x y a + inter x y b + tot x a * tot y b := by
  induction a with
  | nil => simp [inter]
  | cons p a ih =>
    simp only [List.cons_append,inter,tot_cat,tot_cons,ih]
    ring1

theorem inter_map (x y : A → Bit) (a : List B) (f : B → A) :
    inter x y (a.map f) = inter (x ∘ f) (y ∘ f) a := by
  induction a <;> simp [inter,tot_map, *]

theorem inter_congr {x' y' : A → Bit} (hx : ∀ u ∈ a, x u = x' u)
    (hy : ∀ u ∈ a, y u = y' u) : inter x y a = inter x' y' a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    have u := fun v h => hx v (List.mem_cons_of_mem p h)
    have w := fun v h => hy v (List.mem_cons_of_mem p h)
    rw [inter,inter,ih u w,tot_congr w,hx p (by simp)]

theorem inter_zero_left (h : ∀ u ∈ a, x u = 0) : inter x y a = 0 := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rw [inter,h _ (by simp),ih (fun v t => h _ (List.mem_cons_of_mem p t))]
    simp

theorem inter_zero_right (h : ∀ u ∈ a, y u = 0) : inter x y a = 0 := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    have k := fun v t => h v (List.mem_cons_of_mem p t)
    rw [inter,tot_zero k,ih k]
    simp

theorem inter_rev (x y : A → Bit) (a : List A) :
    inter x y a.reverse = inter y x a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rw [List.reverse_cons,inter_cat,ih]
    simp [inter,mul_comm,add_comm]

theorem inter_flip (x y : A → Bit) (a : List A) :
    inter x y a + inter y x a + dot x y a = tot x a * tot y a := by
  induction a with
  | nil => simp [inter,dot]
  | cons p a ih =>
    simp only [inter,dot,tot_cons] at *
    calc
      _ = x p * tot y a + y p * tot x a + x p * y p +
          (inter x y a + inter y x a + tot (fun p => x p * y p) a) := by ring1
      _ = _ := by rw [ih]; ring1

theorem rotate (u : tot x (a ++ b) = 0) (v : tot y (a ++ b) = 0) :
    inter x y (a ++ b) = inter x y (b ++ a) := by
  rw [inter_cat,inter_cat]
  rw [tot_cat,right] at u v
  rw [u,v,add_comm (inter x y a)]

theorem sew (h : tot x (a ++ b) = 0) (k : tot y (b.reverse ++ c) = 0) :
    inter x y (a ++ c) = inter x y (a ++ b) + inter x y (b.reverse ++ c) + dot x y b := by
  rw [tot_cat,right] at h
  rw [tot_cat,tot_reverse,right] at k
  rw [inter_cat,inter_cat,inter_cat,tot_reverse,inter_rev]
  have e := inter_flip x y b
  calc
    _ = inter x y a + inter x y c + (inter x y b + inter y x b + dot x y b) := by
      rw [e,h,k]
    _ = _ := by
      rw [h,k]
      have z := twice (tot x b * tot y c)
      calc
        _ = _ + (tot x b * tot y c + tot x b * tot y c) := (add_zero _).symm.trans (by rw [z])
        _ = _ := by ring1

#print axioms sew

end SCG.Bit
