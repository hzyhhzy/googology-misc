import HardyPad

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

variable {A : Type} {R : A → A → Prop} {N : A → ℕ} {i j a b k m : ℕ}
  {l s : List A}

def Sizes (N : A → ℕ) : ℕ → List A → Prop
  | _, [] => True
  | n, x :: t => N x ≤ n ∧ Sizes N (n+1) t

structure Course (R : A → A → Prop) (N : A → ℕ) (m : ℕ) (l : List A) : Prop where
  bad : l.Pairwise fun x y => ¬R x y
  fits : Sizes N m l

theorem Sizes.mono (h : Sizes N i l) (p : i ≤ j) : Sizes N j l := by
  induction l generalizing i j with
  | nil => trivial
  | cons x t ih => exact ⟨h.1.trans p,ih h.2 (Nat.add_le_add_right p 1)⟩

theorem Sizes.append (h : Sizes N i l) (t : Sizes N (i+l.length) s) : Sizes N i (l ++ s) := by
  induction l generalizing i with
  | nil => exact t
  | cons x l ih =>
    rw [List.length_cons,show i + (l.length+1) = i+1 + l.length by omega] at t
    exact ⟨h.1,ih h.2 t⟩

theorem Course.mono (h : Course R N i l) (p : i ≤ j) : Course R N j l :=
  ⟨h.bad,h.fits.mono p⟩

theorem Course.append (h : Course R N i l) (t : Course R N j s) (p : j ≤ i+l.length)
    (c : ∀ x ∈ l, ∀ y ∈ s, ¬R x y) : Course R N i (l ++ s) :=
  ⟨List.pairwise_append.mpr ⟨h.bad,t.bad,c⟩,h.fits.append (t.fits.mono p)⟩

abbrev size (x : Code) := x.1
abbrev cost (x : SimpleCode) := x.val.1
abbrev Multi := Course subcubic size
abbrev Plain := Course simple cost

variable {x : Code} {t u : List SimpleCode}

structure Group (x : Code) (k : ℕ) (P : ℕ → ℕ → Prop) (t : List SimpleCode) : Prop where
  good : Plain k t
  form : ∀ z ∈ t, ∃ a b, z = tag x a b ∧ P a b

theorem line (h : 4*x.1+2*a+b ≤ k) :
    ∃ t, Group x k (fun i j => i = a ∧ j ≤ b) t ∧ t.length = b+1 := by
  induction b generalizing k with
  | zero =>
    refine ⟨[tag x a 0],⟨⟨by simp,⟨(tag_size x a 0).trans_le h,trivial⟩⟩,?_⟩,rfl⟩
    intro z g
    obtain rfl := List.mem_singleton.mp g
    exact ⟨_,_,rfl,rfl,le_refl _⟩
  | succ b ih =>
    obtain ⟨t,f,j⟩ := ih (k := k+1) (by omega)
    refine ⟨tag x a (b+1) :: t,⟨⟨List.pairwise_cons.mpr ⟨?_,f.good.bad⟩,
      ⟨(tag_size ..).trans_le h,f.good.fits⟩⟩,?_⟩,by simp [j]⟩
    · intro z g m
      obtain ⟨i,l,rfl,rfl,w⟩ := f.form z g
      have := tag_self m
      omega
    intro z g
    rcases List.mem_cons.mp g with rfl|g
    · exact ⟨_,_,rfl,rfl,le_rfl⟩
    obtain ⟨i,l,rfl,rfl,w⟩ := f.form z g
    exact ⟨_,_,rfl,rfl,by omega⟩

theorem block_succ {P : ℕ → ℕ → Prop}
    (g : Group x k (fun i _ => i ≤ a) u) (f : Group x m (fun i j => i = a+1 ∧ P i j) t)
    (p : k ≤ m+t.length) : Group x m (fun i _ => i ≤ a+1) (t++u) := by
  refine ⟨f.good.append g.good p ?_,?_⟩
  · intro z hz w hw l
    obtain ⟨i,r,rfl,rfl,_⟩ := f.form _ hz
    obtain ⟨d,v,rfl,e⟩ := g.form _ hw
    have := tag_self l
    omega
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨i,r,rfl,rfl,_⟩ := f.form _ h
    exact ⟨_,_,rfl,le_rfl⟩
  obtain ⟨i,r,rfl,q⟩ := g.form _ h
  exact ⟨_,_,rfl,by omega⟩

theorem block (h : 4*x.1+2*a+b ≤ k) :
    ∃ t, Group x k (fun i _ => i ≤ a) t ∧ 2^a*(b+1) ≤ t.length := by
  induction a generalizing b k with
  | zero =>
    obtain ⟨t,f,j⟩ := line h
    refine ⟨t,⟨f.good,?_⟩,by simp [j]⟩
    intro z g
    obtain ⟨_,_,rfl,rfl,_⟩ := f.form z g
    exact ⟨_,_,rfl,le_rfl⟩
  | succ a ih =>
    obtain ⟨t,f,j⟩ := line h
    obtain ⟨u,g,r⟩ := ih (k := k+t.length) (b := 2*b+1) (by omega)
    refine ⟨t++u,block_succ (P := fun _ v => v ≤ b) g f le_rfl,?_⟩
    rw [List.length_append,Nat.pow_succ,Nat.mul_assoc,show 2*(b+1) = 2*b+1+1 by omega]
    exact r.trans (Nat.le_add_left ..)

theorem small_block (h : 4*x.1+2 ≤ k) :
    ∃ t, Group x k (fun i _ => i ≤ 1) t ∧ 4 ≤ t.length := by
  obtain ⟨t,f,j⟩ := line (x := x) (a := 1) (b := 0) (k := k) h
  obtain ⟨u,g,r⟩ := block (x := x) (a := 0) (b := 2) (k := k+t.length) (by omega)
  exact ⟨_,block_succ (P := fun _ j => j ≤ 0) g f le_rfl,by
    rw [List.length_append]
    change 3 ≤ u.length at r
    omega⟩

def Covers (l : List Code) (t : List SimpleCode) :=
  ∀ z ∈ t, ∃ y ∈ l, ∃ a b, z = tag y a b

theorem bind {P : ℕ → ℕ → Prop} {l : List Code}
    (g : Group x k P t) (v : Plain m u) (c : Covers l u) (p : m ≤ k+t.length)
    (q : ∀ y ∈ l, ¬subcubic x y) :
    Plain k (t++u) ∧ Covers (x::l) (t++u) := by
  refine ⟨g.good.append v p ?_,?_⟩
  · intro z hz w hw a
    obtain ⟨_,_,rfl,_⟩ := g.form _ hz
    obtain ⟨y,o,_,_,rfl⟩ := c _ hw
    exact q y o (tag_reflect a)
  intro z hz
  rcases List.mem_append.mp hz with a|a
  · obtain ⟨i,j,rfl,_⟩ := g.form _ a
    exact ⟨x,List.mem_cons_self,_,_,rfl⟩
  obtain ⟨y,o,_,_,rfl⟩ := c _ a
  exact ⟨y,List.mem_cons_of_mem _ o,_,_,rfl⟩

theorem simple_convert {l : List Code} (v : Multi m l) :
    ∃ t, Plain (4*m+2) t ∧ Covers l t ∧ 4*l.length ≤ t.length := by
  induction l generalizing m with
  | nil => exact ⟨[],⟨by simp,trivial⟩,by simp [Covers],le_rfl⟩
  | cons x l ih =>
    obtain ⟨q,r⟩ := List.pairwise_cons.mp v.bad
    obtain ⟨u,g,c,j⟩ := ih (m := m+1) ⟨r,v.fits.2⟩
    have h : x.1 ≤ m := v.fits.1
    obtain ⟨t,f,d⟩ := small_block (x := x) (k := 4*m+2) (by omega)
    obtain ⟨z,k⟩ := bind f g c (by omega) q
    exact ⟨_,z,k,by rw [List.length_cons,List.length_append]; omega⟩

#print axioms block
#print axioms simple_convert

end
end SCG.Hardy
