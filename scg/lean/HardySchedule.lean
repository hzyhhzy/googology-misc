import HardyElementary

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

/-! A single excluded graph permits an arbitrary fixed number of initial
exponential expansions. The same construction handles every later term. -/
variable {x y g : Code} {a b c d i j k m n h : ℕ} {t u : List SimpleCode}
  {l : List Code}

abbrev token (x : Code) (c : ℕ) := (tag x 0 c).val
abbrev pack (x : Code) (c a b : ℕ) := tag (token x c) a b

theorem token_cost (x : Code) (c : ℕ) : (token x c).1 = 4*x.1+c := by
  simp [token,tag_size]

theorem pack_reflect (e : simple (pack x c a b) (pack y d i j)) : subcubic x y :=
  tag_reflect (a := 0) (b := c) (c := 0) (d := d) (tag_reflect e)

theorem pack_self (e : simple (pack x c a b) (pack x d i j)) : c ≤ d := by
  have q : simple (tag x 0 c) (tag x 0 d) := tag_reflect e
  exact ((tag_self q).resolve_left (lt_irrefl _)).2

def Quota (f : ℕ → ℕ) : ℕ → List Code → Prop
  | _, [] => True
  | n, x :: l => x.1 ≤ f n ∧ Quota f (n+1) l

def Body (l : List Code) (t : List SimpleCode) :=
  ∀ z ∈ t, ∃ x ∈ l, ∃ a b, z = pack x 0 a b

def Protect (g : Code) (d : ℕ) (t : List SimpleCode) :=
  ∀ c, d ≤ c → ∀ a b, ∀ z ∈ t, ¬simple (pack g c a b) z

theorem protect_zero (h : Body l t) (q : ∀ z ∈ l, ¬subcubic g z) : Protect g 0 t := by
  intro c _ a b z hz e
  obtain ⟨x,hx,_,_,rfl⟩ := h _ hz
  exact q x hx (pack_reflect e)

theorem buffer (a : ℕ) : 2^(a+6) = 64*2^a := by
  rw [Nat.pow_add,Nat.mul_comm]

theorem service {f : ℕ → ℕ} (ef : ∀ n, f n ≤ tower h n)
    (q : l.Pairwise fun x y => ¬subcubic x y) (r : Quota f n l) :
    ∃ t, Plain (64*tower h (n+1)) t ∧ Body l t ∧ l.length ≤ t.length := by
  induction l generalizing n with
  | nil => exact ⟨[],⟨by simp,trivial⟩,by simp [Body],le_rfl⟩
  | cons x l ih =>
    obtain ⟨s,v⟩ := List.pairwise_cons.mp q
    obtain ⟨u,w,y,z⟩ := ih (n := n+1) v r.2
    let a := tower h (n+1)
    have p : x.1 ≤ a := (r.1.trans (ef n)).trans (tower.rise _ (Nat.le_succ _))
    have pos : n+1 ≤ a := tower.id_le ..
    obtain ⟨t,b,d⟩ := block (x := token x 0) (a := a+6) (b := 0) (k := 64*a)
      (by rw [token_cost]; omega)
    rw [Nat.mul_one,buffer] at d
    have j : 64*tower h ((n+1)+1) ≤ t.length :=
      (Nat.mul_le_mul_left _ (tower.shift h (n+1))).trans d
    refine ⟨t++u,b.good.append w (j.trans (Nat.le_add_left ..)) ?_,?_,?_⟩
    · intro f g o e p
      obtain ⟨_,_,rfl,_⟩ := b.form _ g
      obtain ⟨k,m,_,_,rfl⟩ := y _ e
      exact s _ m (pack_reflect p)
    · intro f g
      rcases List.mem_append.mp g with g|g
      · obtain ⟨_,_,rfl,_⟩ := b.form _ g
        exact ⟨_,List.mem_cons_self,_,_,rfl⟩
      obtain ⟨k,m,_,_,rfl⟩ := y _ g
      exact ⟨k,List.mem_cons_of_mem _ m,_,_,rfl⟩
    rw [List.length_cons,List.length_append]
    have := Nat.two_pow_pos a
    omega

def allowance (g : Code) (h j n : ℕ) := 16*g.1 + 4*h + 64*tower j (n+1)

theorem boost_marks (p : j+d = h) (r : Plain (allowance g h h n) u) (q : Protect g 0 u) :
    ∃ t, Plain (allowance g h j n) t ∧ Protect g d t ∧
      u.length ≤ t.length ∧ (0 < d → n + u.length ≤ t.length) ∧
      ∀ x ∈ t, x ∈ u ∨ ∃ c a b, x = pack g c a b := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = h := p
    exact ⟨u,r,q,le_rfl,(fun e => (Nat.lt_irrefl _ e).elim),fun _ m => .inl m⟩
  | succ d ih =>
    obtain ⟨s,v,w,z,_,forms⟩ := ih (j := j+1) (by omega)
    let a := tower j (n+1)
    have pos : n+1 ≤ a := tower.id_le ..
    obtain ⟨t,b,c⟩ := block (x := token g d) (a := a+6) (b := 0)
      (k := allowance g h j n)
      (by rw [token_cost]; unfold allowance; unfold a at *; omega)
    rw [Nat.mul_one,buffer] at c
    have ex : allowance g h (j+1) n ≤ allowance g h j n+t.length := by
      unfold allowance
      rw [tower.succ]
      unfold a at *
      omega
    refine ⟨t++s,b.good.append v ex ?_,?_,?_,?_,?_⟩
    · intro x hx y hy e
      obtain ⟨_,_,rfl,_⟩ := b.form _ hx
      exact w d le_rfl _ _ _ hy e
    · intro r k a' b' x hx e
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨_,_,rfl,_⟩ := b.form _ h
        have := pack_self e
        omega
      exact w r (by omega) a' b' _ h e
    · rw [List.length_append]
      omega
    · intro _
      have e : a < 2^a := Nat.lt_two_pow_self
      rw [List.length_append]
      omega
    intro x u
    rcases List.mem_append.mp u with h|h
    · obtain ⟨i,j,rfl,_⟩ := b.form _ h
      exact .inr ⟨d,i,j,rfl⟩
    exact forms x h

theorem boost (p : j+d = h) (r : Plain (allowance g h h n) u) (q : Protect g 0 u) :
    ∃ t, Plain (allowance g h j n) t ∧ Protect g d t ∧
      u.length ≤ t.length ∧ (0 < d → n + u.length ≤ t.length) := by
  obtain ⟨t,a,b,c,e,_⟩ := boost_marks p r q
  exact ⟨t,a,b,c,e⟩

def initial (g : Code) (h n : ℕ) := 16*g.1 + 4*h + 64*(n+1)

theorem schedule (f : ℕ → ℕ) (s : Elementary f) :
    ∃ h, ∀ (n : ℕ) (g : Code) (l : List Code),
      (∀ y ∈ l, ¬subcubic g y) → (l.Pairwise fun x y => ¬subcubic x y) → Quota f n l →
      ∃ t, Plain (initial g h n) t ∧ n+l.length ≤ t.length := by
  obtain ⟨h,hf⟩ := s
  refine ⟨h+1,?_⟩
  intro n g l v q r
  obtain ⟨u,b,m,d⟩ := service (h := h+1) (fun i => (hf i).trans (tower.step h _).le) q r
  have p := b.mono (j := allowance g (h+1) (h+1) n) (Nat.le_add_left ..)
  obtain ⟨t,k,_,_,z⟩ := boost (d := h+1) (j := 0) (Nat.zero_add _) p (protect_zero m v)
  exact ⟨_,k,(Nat.add_le_add_left d n).trans (z (Nat.succ_pos _))⟩

#print axioms schedule

end
end SCG.Hardy
