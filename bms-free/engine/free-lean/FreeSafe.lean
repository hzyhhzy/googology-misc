import FreeThin
/-!
A certificate for simultaneous demotion of top-row edges. A pair R a b says
that b still reaches a in the penultimate row after any permitted reset.
A pair C a b also requires strictness at the next demoted controls.
-/
namespace BM.Table.Free.Demotion
set_option autoImplicit false
variable {r u w a b i j k s t x y d e : Nat}
variable {P Q : Table (r+1)}
variable {R C : Nat → Nat → Prop}

structure Safe (Q : Table (r+1)) (R : Nat → Nat → Prop) : Prop where
  le : ∀ {a b}, R a b → a ≤ b
  down : ∀ {a b}, R a b → a < b → b ≤ Q.n → R a (Q.p b r)
  up : ∀ {a i}, i ≤ Q.n → R a (Q.p i (r+1)) → a < Q.p i (r+1) → R a i

def Cell (R C : Nat → Nat → Prop) (a b x y : Nat) : Prop :=
  (b = y ∧ (0 < a → R a x)) ∨
  (0 < b ∧ y = 0 ∧ x = b ∧ (0 < a → C a b))

structure Cert (P Q : Table (r+1)) (R C : Nat → Nat → Prop) : Prop where
  row : 0 < r
  size : P.n = Q.n
  safe : Safe Q R
  strong : ∀ {a b}, C a b → R a b ∧ a < b
  next : ∀ {a b}, C a b → b ≤ P.n → P.p b (r+1) ≠ Q.p b (r+1) → C a (P.p b (r+1))
  closed : ∀ {i}, i ≤ P.n → P.p (Q.p i (r+1)) (r+1) = Q.p (Q.p i (r+1)) (r+1)
  low : ∀ {i}, i ≤ P.n → ∀ s, 0 < s → s < r → P.p i s = Q.p i s
  cell : ∀ {i}, i ≤ P.n → Cell R C (P.p i r) (P.p i (r+1)) (Q.p i r) (Q.p i (r+1))

theorem Cell.map {R' C' : Nat → Nat → Prop} {f : Nat → Nat} (z : Cell R C a b x y)
    (f0 : f 0 = 0) (fp : ∀ {i}, 0 < i → 0 < f i)
    (tr : 0 < a → R a x → R' (f a) (f x))
    (tc : 0 < a → C a b → C' (f a) (f b)) :
    Cell R' C' (f a) (f b) (f x) (f y) := by
  have pos : 0 < f a → 0 < a := by
    intro h
    by_cases d : a = 0
    · rw [d,f0] at h;omega
    omega
  rcases z with ⟨e,h⟩ | ⟨p,e,k,h⟩
  · exact .inl ⟨congrArg f e,fun g => tr (pos g) (h (pos g))⟩
  exact .inr ⟨fp p,by rw [e,f0],congrArg f k,fun g => tc (pos g) (h (pos g))⟩

theorem Cell.restrict {R' C' : Nat → Nat → Prop} (z : Cell R C a b x y)
    (tr : R a x → R' a x) (tc : C a b → C' a b) : Cell R' C' a b x y :=
  z.map (f := id) rfl (fun p => p) (fun _ => tr) (fun _ => tc)

theorem Cert.drop (z : Cert P Q R C) : Cert P.drop Q.drop R C := by
  have h := z.size
  refine ⟨z.row,by simp [h],⟨z.safe.le,?_,?_⟩,z.strong,?_,?_,?_,?_⟩
  · intro a b l ab bn
    rw [drop_n] at bn
    rw [drop_p (by omega : b < Q.n)]
    exact z.safe.down l ab (by omega)
  · intro a i hi m k
    rw [drop_n] at hi
    by_cases j : 0 < i
    · rw [drop_p (by omega : i < Q.n)] at m k
      exact z.safe.up (by omega) m k
    rw [show i = 0 by omega,zero] at k;omega
  · intro a b m bn k
    rw [drop_n] at bn
    have := (z.strong m).2
    rw [drop_p (by omega : b < P.n),drop_p (by omega : b < Q.n)] at k
    rw [drop_p (by omega : b < P.n)]
    exact z.next m (by omega) k
  · intro i hi
    rw [drop_n] at hi
    by_cases j : 0 < i
    · have := Q.lt j (r+1)
      rw [drop_p (by omega : i < Q.n),drop_p (by omega : Q.p i (r+1) < P.n),
        drop_p (by omega : Q.p i (r+1) < Q.n)]
      exact z.closed (by omega)
    simp [show i = 0 by omega]
  · intro i hi s hs sr
    rw [drop_n] at hi
    by_cases j : 0 < i
    · rw [drop_p (by omega : i < P.n),drop_p (by omega : i < Q.n)]
      exact z.low (by omega) s hs sr
    simp [show i = 0 by omega]
  intro i hi
  rw [drop_n] at hi
  by_cases j : 0 < i
  · simp only [drop_p (by omega : i < P.n),drop_p (by omega : i < Q.n)]
    exact z.cell (by omega)
  simp [show i = 0 by omega,Cell]

/-- The two images of a relation on addresses, including the new controlling column. -/
inductive Lift (u w : Nat) (R : Nat → Nat → Prop) : Nat → Nat → Prop where
  | old {a b : Nat} : R a b → b < u + w → Lift u w R a b
  | fresh {a b : Nat} : R a b → Lift u w R (move u w a) (move u w b)

theorem ref_lt (h : move u w a < move u w b) : a < b := by
  unfold move at h;split at h <;> split at h <;> omega

theorem inj (e : move u w a = move u w b) : a = b := by
  unfold move at e;split at e <;> split at e <;> omega

theorem Lift.mono (l : Lift u w R a b) (d : ∀ {x y}, R x y → x ≤ y) : a ≤ b := by
  cases l with
  | old p _ => exact d p
  | fresh p =>
    have := d p
    unfold move; split <;> split <;> omega

theorem Lift.before (l : Lift u w R a b) (d : ∀ {x y}, R x y → x ≤ y)
    (h : b < u+w) : R a b := by
  cases l with
  | old p _ => exact p
  | @fresh x y p =>
    have := d p
    have : y < u := by unfold move at h;split at h <;> omega
    rw [move_lt this,move_lt (by omega : x < u)]
    exact p

theorem Lift.source (l : Lift u w R a (move u w b)) (d : ∀ {x y}, R x y → x ≤ y) :
    ∃ c, R c b ∧ a = move u w c := by
  generalize hb : move u w b = v at l
  cases l with
  | old p h =>
    have : b < u := by unfold move at hb; split at hb <;> omega
    rw [move_lt this] at hb
    subst v
    have := d p
    exact ⟨a,p,(move_lt (by omega : a < u) _).symm⟩
  | fresh p =>
    cases inj hb
    exact ⟨_,p,rfl⟩

end BM.Table.Free.Demotion
