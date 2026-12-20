import BMProtected
/-! Clearing the last column from a positive row preserves local order. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


def erase (P : Table h) (m : Nat) := P.weaken m 0

@[simp] theorem erase_n (P : Table h) (m : Nat) : (P.erase m).n = P.n := rfl

theorem erase_below (P : Table h) (hi : i ≤ P.n) (h : i < P.n ∨ r < m) :
    (P.erase m).p i r = P.p i r := P.weaken_fixed _ hi h

theorem erase_above (P : Table h) (hm : 0 < m) (hr : m ≤ r) :
    (P.erase m).p P.n r = 0 := by
  by_cases e : P.n=0
  · rw [show (P.erase m).p P.n r = (P.erase m).p 0 r by rw [e],zero]
  by_cases hh : h < m
  · exact above _ (by omega) _
  rcases Nat.eq_or_lt_of_le hr with eq|lt
  · rw [←eq];exact weaken_at (by omega) hm (by omega)
  exact P.weaken_high _ lt

theorem erase_le (P : Table h) (hi : i ≤ P.n) (hm : 0 < m) (r : Nat) :
    (P.erase m).p i r ≤ P.p i r := by
  by_cases old : i < P.n ∨ r < m
  · rw [P.erase_below hi old];omega
  rw [show i=P.n by omega,P.erase_above hm (by omega)]
  omega

theorem Rival.erase (w : Rival P i y) (hy : i < y) (hm : 0 < m) :
    Rival (P.erase m) i y := by
  intro k hk hu st mt r hr er
  rw [erase_n] at hu
  rw [P.erase_below (by omega : i+k ≤ P.n) (.inl (by omega))]
  by_cases new : y+k = P.n ∧ m ≤ r
  · rw [new.1,P.erase_above hm new.2];omega
  rw [P.erase_below hu (by omega : y+k < P.n ∨ r < m)]
  apply w k hk hu _ _ r hr
  · intro j hj hj'
    have z := er j hj hj'
    rw [P.erase_below hu (by omega : y+k < P.n ∨ j < m),
      P.erase_below (by omega : i+k ≤ P.n) (.inl (by omega))] at z
    exact z
  · intro t ht ht'
    exact Nat.le_trans (st t ht ht') (P.erase_le (by omega) hm _)
  intro t ht ht' j hj
  have z := mt t ht ht' j hj
  rw [P.erase_below (by omega : y+t ≤ P.n) (.inl (by omega)),
    P.erase_below (by omega : i+t ≤ P.n) (.inl (by omega))] at z
  exact z


theorem Ordered.erase (o : Ordered P a) (hm : 0 < m) : Ordered (P.erase m) a := by
  intro r i y hi p
  have h1 := p.lt
  have h2 : y ≤ P.n := p.le
  have prior : ∀ t, y < P.n ∨ t < m → (P.erase m).p y t = P.p y t :=
    fun _ h => P.erase_below h2 h
  have earlier : ∀ t, (P.erase m).p i t = P.p i t :=
    fun _ => P.erase_below (by omega) (.inl (by omega))
  by_cases h : y = P.n ∧ m ≤ r+1
  · refine ⟨?_,fun _ t ht hv => by rw [erase_n] at hv;omega⟩
    intro j hj _
    rw [h.1,P.erase_above hm (by omega : m ≤ j)];omega
  have b : Pair P r i y := by
    refine ⟨p.row,p.pos,h1,h2,?_,?_⟩
    · exact p.path.same fun _ _ hj => (P.erase_below (by omega) (by omega)).symm
    have e := p.eq
    rw [earlier,prior _ (by omega)] at e
    exact e
  have good := o hi b
  refine ⟨?_,?_⟩
  · intro j hj eq
    by_cases z : y = P.n ∧ m ≤ j
    · rw [z.1,P.erase_above hm z.2];omega
    rw [earlier,prior j (by omega)]
    apply good.lead _ hj
    intro t ht ht'
    rw [←earlier,←prior t (by omega),eq _ ht ht']
  intro tie
  by_cases e : y=P.n
  · intro t ht hv;rw [erase_n] at hv;omega
  apply Rival.erase _ h1 hm
  apply good.next
  intro j hj
  rw [←earlier,←prior j (by omega),tie _ hj]

end BM.Table
