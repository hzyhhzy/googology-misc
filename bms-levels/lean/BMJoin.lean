import BMRebase
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y A : Table h}
  {f g F : Nat → Nat}

def retarget (t a : Nat) (f : Nat → Nat) (x : Nat) :=
  if x ≤ t then f x else a+(x-t)

theorem retarget_old (hi : i ≤ t) (a : Nat) (f : Nat → Nat) :
    retarget t a f i = f i := if_pos hi

theorem retarget_new (hi : t < i) (a : Nat) (f : Nat → Nat) :
    retarget t a f i = a+(i-t) := if_neg (Nat.not_le_of_lt hi)

theorem retarget_next (hi : 0 < i) (a t : Nat) (f : Nat → Nat) :
    retarget t a f (t+i) = a+i := by rw [retarget_new (by omega)];omega

theorem Emb.retarget_mono (e : Emb (P.take t) A f) (ht : t ≤ P.n)
    (hij : i < j) : retarget t A.n f i < retarget t A.n f j := by
  by_cases old : j ≤ t
  · rw [retarget_old old,retarget_old (by omega : i ≤ t)]
    exact e.mono hij (by rw [take_n];omega)
  rw [retarget_new (by omega : t < j)]
  by_cases hx : i ≤ t
  · rw [retarget_old hx]
    have := e.size (by rw [take_n];omega : i ≤ (P.take t).n)
    omega
  rw [retarget_new (by omega : t < i)]
  omega

def join (A P : Table h) (t : Nat) (f : Nat → Nat) : Table h :=
  build h (A.n+(P.n-t)) fun x r =>
    if x ≤ A.n then A.p x r
    else retarget t A.n f (P.p (t+(x-A.n)) r)

@[simp] theorem join_n (A P : Table h) (t : Nat) (f : Nat → Nat) :
    (A.join P t f).n = A.n+(P.n-t) := rfl

theorem join_pre (A P : Table h) (t : Nat) (f : Nat → Nat) :
    Pre A (A.join P t f) := by
  refine ⟨by rw [join_n];omega,?_⟩
  intro i hi r
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hh : h < r
  · rw [A.above hh,(A.join P t f).above hh]
  unfold join
  rw [build_p (by omega) (by omega) (by omega)] <;> simp only [if_pos hi]
  exact A.lt (by omega) _

theorem join_take (A P : Table h) (t : Nat) (f : Nat → Nat) :
    (A.join P t f).take A.n = A := (A.join_pre _ _ _).take_eq

theorem Emb.join_eq (e : Emb (P.take t) A f) (ht : t ≤ P.n) (hi : t < i)
    (hi' : i ≤ P.n) (hr : 0 < r) : (A.join P t f).p (A.n+(i-t)) r =
      retarget t A.n f (P.p i r) := by
  by_cases hh : h < r
  · rw [P.above hh,(A.join P t f).above hh,retarget_old (Nat.zero_le _),e.zero]
  have low := e.retarget_mono ht (P.lt (by omega : 0 < i) r)
  rw [retarget_new hi] at low
  unfold join
  rw [build_p (by omega) hr (by omega)] <;>
    simp only [if_neg (by omega : ¬A.n+(i-t) ≤ A.n),Nat.add_sub_cancel_left,
      Nat.add_sub_of_le (Nat.le_of_lt hi)]
  exact low

theorem Emb.join (e : Emb (P.take t) A f) (ht : t ≤ P.n) :
    Rebase P (A.join P t f) t A.n (retarget t A.n f) := by
  have eq : (P.take t).n = t := Nat.min_eq_left ht
  have b : f t ≤ A.n := e.size (Nat.le_of_eq eq.symm)
  have ex : ∀ {i}, t < i → i ≤ P.n → ∀ r, 0 < r →
      (A.join P t f).p (retarget t A.n f i) r = retarget t A.n f (P.p i r) :=
    fun hi hi' _ hr => by rw [retarget_new hi,e.join_eq ht hi hi' hr]
  refine ⟨⟨by rw [retarget_old (Nat.zero_le _),e.zero],?_,
    fun hij _ => e.retarget_mono ht hij,?_⟩,ht,by rw [retarget_old (Nat.le_refl _)];exact b,
    by rw [join_n];omega,fun hi _ => retarget_new hi _ _,ex⟩
  · rw [join_n]
    rcases Nat.eq_or_lt_of_le ht with he|he
    · rw [← he,retarget_old (Nat.le_refl _)]
      omega
    rw [retarget_new he]
    exact Nat.le_refl _
  intro i hi r hr
  by_cases old : i ≤ t
  · rw [retarget_old old,retarget_old (Nat.le_trans (P.le _ _) old),←P.take_p old]
    exact (e.extend (A.join_pre _ _ _)).hit (by omega) _
  rw [← ex (by omega) hi _ hr]
  exact .one _ _ _

theorem Rebase.unique (e : Rebase X P t a f) (d : Rebase X Q t a g)
    (bg : P.take a = Q.take a) (same : ∀ i, i ≤ t → f i = g i) : P = Q := by
  have := e.length
  have := d.length
  apply Table.ext (by omega)
  intro i _ hi r hr _
  by_cases old : i ≤ a
  · rw [←P.take_p old,bg,Q.take_p old]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
  have hu : 0 < u := by omega
  have hv : t+u ≤ X.n := by omega
  rw [e.row hu hv hr,d.row hu hv hr]
  by_cases h : X.p (t+u) r ≤ t
  · exact same _ h
  have htl := Nat.le_trans (X.le _ r) hv
  rw [e.place (by omega) htl,d.place (by omega) htl]

end BM.Table
