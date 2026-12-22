import SCGConnected

namespace SCG
noncomputable section
open scoped Classical
variable {V W I J : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t u : Set V} {x y z : V}
/-- Vertices on a line, edges drawn as chords on one side. -/
structure Chords (E : ℕ → ℕ → Prop) : Prop where
  rev : ∀ {a b}, E a b → E b a
  nc : ∀ {a b c d}, a < b → b < c → c < d → E a c → E b d → False

namespace Chords
variable {E : ℕ → ℕ → Prop} {l r i j m : ℕ} {B : I → Set ℕ}

def Sealed (E : ℕ → ℕ → Prop) (l r : ℕ) :=
  ∀ i j, l < i → i < r → E i j → l ≤ j ∧ j ≤ r

theorem edge (h : Chords E) (e : E l r) : Sealed E l r := by
  intro x y a b u
  constructor
  · exact le_of_not_gt fun v => h.nc v a b (h.rev u) e
  exact le_of_not_gt fun v => h.nc a b v e u

theorem pivot (h : Chords E) (u : Sealed E l r) (size : l+1 < r) :
    ∃ m, l < m ∧ m < r ∧ Sealed E l m ∧ Sealed E m r := by
  have ex (n : ℕ) (hn : l < n) :
      ∃ m, l < m ∧ m ≤ n ∧ (m = l+1 ∨ E l m) ∧ ∀ j, m < j → j ≤ n → ¬ E l j := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases a : l < n
      · by_cases b : E l (n+1)
        · exact ⟨n+1,hn,le_rfl,Or.inr b,by intros; omega⟩
        obtain ⟨m,k,v,w,g⟩ := ih a
        refine ⟨m,k,by omega,w,?_⟩
        intro j t z
        rcases z.eq_or_lt with rfl|e
        · exact b
        exact g j t (by omega)
      exact ⟨l+1,by omega,by omega,Or.inl rfl,by intros; omega⟩
  obtain ⟨m,a,b,w,g⟩ := ex (r-1) (by omega)
  have k : Sealed E l m := w.elim (fun e => by intro x y p q; omega) h.edge
  refine ⟨m,a,by omega,k,?_⟩
  intro x y p q v
  obtain ⟨t,z⟩ := u x y (a.trans p) q v
  refine ⟨le_of_not_gt fun n => ?_,z⟩
  rcases t.eq_or_lt with rfl|t
  · exact g x p (by omega) (h.rev v)
  exact p.not_ge (k y x t n (h.rev v)).2

/-- If a connected set meets the open interval and misses both
endpoints of a separating chord, it stays in the open interval. -/
theorem inside (u : Sealed E l r) {s : Set ℕ} (k : Joined E s)
    (a : l ∉ s) (b : r ∉ s) (n : i ∈ s) (p : l < i) (q : i < r) :
    ∀ j ∈ s, l < j ∧ j < r := by
  refine k.go (fun j => l < j ∧ j < r) ?_ i n ⟨p,q⟩
  rintro x _ y y' e ⟨x1,x2⟩
  obtain ⟨z,w⟩ := u x y x1 x2 e
  exact ⟨z.lt_of_ne (fun eq => a (eq.symm ▸ y')),w.lt_of_ne (fun eq => b (eq ▸ y'))⟩

def Traps (B : I → Set ℕ) (l r : ℕ) :=
  ∀ a, l ∉ B a → r ∉ B a → ∀ i ∈ B a, l < i ∧ i < r

theorem trap (u : Sealed E l r) (k : Bramble E B) {a : I}
    (t : ∀ i ∈ B a, l < i ∧ i < r) : Traps B l r := by
  intro b p q
  obtain ⟨i,hi,j,hj,e⟩ := k.pair a b
  obtain ⟨x,y⟩ := t i hi
  rcases e with rfl|e
  · exact inside u (k.conn b) p q hj x y
  obtain ⟨z,w⟩ := u i j x y e
  exact inside u (k.conn b) p q hj (z.lt_of_ne (fun eq => p (eq.symm ▸ hj)))
    (w.lt_of_ne (fun eq => q (eq ▸ hj)))

theorem triple {l r : ℕ} (h : Chords E) (k : Bramble E B) (u : Sealed E l r) (t : Traps B l r) :
    ∃ a b c, ∀ i, a ∈ B i ∨ b ∈ B i ∨ c ∈ B i := by
  by_cases size : l+1 < r
  swap
  · refine ⟨l,r,l,?_⟩
    intro i
    obtain ⟨x,m⟩ := (k.conn i).some
    by_contra! no
    have := t i no.1 no.2.1 x m
    omega
  obtain ⟨m,p,q,v,w⟩ := h.pivot u size
  by_cases hit : ∀ i, l ∈ B i ∨ m ∈ B i ∨ r ∈ B i
  · exact ⟨l,m,r,hit⟩
  push Not at hit
  obtain ⟨a,d,n,e⟩ := hit
  obtain ⟨x,z⟩ := (k.conn a).some
  obtain ⟨lx,rx⟩ := t a d e x z
  rcases lt_or_ge x m with lt|ge
  · exact triple h k v (trap v k (a := a) (inside v (k.conn a) d n z lx lt))
  have mx := ge.lt_of_ne (fun eq => n (eq.symm ▸ z))
  exact triple h k w (trap w k (a := a) (inside w (k.conn a) n e z mx rx))
termination_by r-l
decreasing_by all_goals omega

theorem hit (h : Chords E) (k : Bramble E B) (n : ℕ) (bd : ∀ i j, E i j → j ≤ n)
    (v : ∀ a i, i ∈ B a → i ≤ n) :
    ∃ a b c, ∀ i, a ∈ B i ∨ b ∈ B i ∨ c ∈ B i := by
  apply h.triple k (l := 0) (r := n) (fun i j _ _ e => ⟨Nat.zero_le _,bd i j e⟩)
  intro i a b x m
  exact ⟨(Nat.zero_le _).lt_of_ne (fun e => a (e.symm ▸ m)),
    (v i x m).lt_of_ne (fun e => b (e ▸ m))⟩

#print axioms hit
end Chords

end
end SCG
