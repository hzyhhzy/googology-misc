import ParenRowFinish
/-!
Relative comparisons after a frozen prefix. Column n starts
the extra material. The anchor t can be used through row m.
Compare old endpoints on the frozen prefix by itself.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def Inspect (n t m r a b : Nat) :=
  b < n ∨ n ≤ a ∨ 0 < r ∧ (a < t ∨ a=t ∧ r<m)

structure Band (P : Table h) (n t m : Nat) : Prop where
  ord : P.Ordinary
  pos : 0 < t
  before : t < n
  start : n ≤ P.n
  width : P.n+t < n+n
  first : ∀ ⦃i⦄, n ≤ i → i ≤ P.n → t ≤ P.p i 1
  outer : ∀ ⦃i j⦄, n ≤ i → i ≤ P.n → 0 < j → P.p i j < n → Safe t m j (P.p i j)

structure Fair (P : Table h) (n t m : Nat) : Prop extends Band P n t m where
  frozen : (P.take (n-1)).Good
  order : ∀ ⦃r a b⦄, n≤b → Inspect n t m r a b → P.Pair r a b → P.InOrder r a b

namespace Band

theorem mp (w : Band P n t m) : P.Marked := w.ord.marked
theorem pre (w : Band P n t m) (e : Pre Q P) (a : n ≤ Q.n) :
    Band Q n t m := by
  refine ⟨w.ord.desc e.desc,w.pos,w.before,a,by have := w.width;have := e.le;omega,?_,?_⟩
  · intro i hi he;rw [e.eq he];exact w.first hi (Nat.le_trans he e.le)
  intro i j hi he hj
  rw [e.eq he]
  exact w.outer hi (Nat.le_trans he e.le) hj

theorem root (w : Band P n t m) (l : P.Live) (lt : P.root < n) :
    Safe t m P.top P.root := by
  rw [l.root_eq] at lt ⊢
  exact w.outer w.start (Nat.le_refl _) l lt

theorem root_le (w : Band P n t m) (l : P.Live) (lt : P.root < n) :
    P.root ≤ t := (w.root l lt).le

theorem old (w : Band P n t m) (l : P.Live) (ha : P.root < n)
    (hu : 0 < j) (hf : b+j*P.w+t < n+n) : b<n := by
  have := w.start
  have := w.root_le l ha
  have := l.root_w
  have s := Nat.mul_le_mul_right P.w hu
  rw [Nat.one_mul] at s
  omega

theorem read (w : Band P n t m) (l : P.Live) (high : n ≤ P.root ∨ 1 < P.top)
    (a : i=P.root ∨ P.n ≤ i) : Inspect n t m (P.top-1) i j := by
  unfold Inspect
  have := w.start
  by_cases h : P.root < n
  · have := w.root l h
    unfold Safe at this
    have := w.pos
    omega
  omega

end Band

namespace Fair

theorem pre (w : Fair P n t m) (e : Pre Q P) (a : n ≤ Q.n) :
    Fair Q n t m :=
  ⟨w.toBand.pre e a,by
    rw [←e.take_eq,take_take,Nat.min_eq_right (by omega)]
    exact w.frozen,fun _ _ _ hb ok p => (w.order hb ok (p.pre e)).pre e (Nat.le_of_lt p.lt) p.le⟩

theorem inner (w : Fair P n t m) (a : n ≤ i) : P.Ordered i :=
  fun _ _ _ hi p => w.order (by have := p.lt;omega) (.inr (.inl (Nat.le_trans a hi))) p

end Fair
end BM.Table
