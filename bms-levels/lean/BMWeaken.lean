import BMDelete
/-!
Replacing the high part of the last column by one of its ancestors.
This also implements truncation of a row suffix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}

def weaken (P : Table h) (m a : Nat) := build h P.n fun i r =>
  if i < P.n ∨ r < m then P.p i r else if r = m then a else 0

@[simp] theorem weaken_n (P : Table h) (m a : Nat) : (P.weaken m a).n = P.n := rfl

theorem weaken_fixed (P : Table h) (a : Nat) (hi : i ≤ P.n) (e : i < P.n ∨ r < m) :
    (P.weaken m a).p i r = P.p i r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  unfold weaken
  rw [build_p hi (by omega) (by omega)]
  · rw [if_pos e]
  rw [if_pos e];exact P.lt (by omega) _

theorem weaken_common (P : Table h) (m a : Nat) : Common (P.weaken m a) P :=
  ⟨rfl,fun _ hi _ => P.weaken_fixed a (Nat.le_of_lt hi) (.inl hi)⟩

theorem weaken_low (P : Table h) (a : Nat) (hr : r < m) :
    (P.weaken m a).p P.n r = P.p P.n r :=
  P.weaken_fixed _ (Nat.le_refl _) (.inr hr)

theorem weaken_at (ha : a < P.n) (hm : 0 < m) (hh : m ≤ h) :
    (P.weaken m a).p P.n m = a := by
  unfold weaken
  rw [build_p (Nat.le_refl _) hm hh] <;> simp [ha]

theorem weaken_high (P : Table h) (a : Nat) (hr : m < r) :
    (P.weaken m a).p P.n r = 0 := by
  by_cases hz : P.n = 0
  · rw [show (P.weaken m a).p P.n r = (P.weaken m a).p 0 r by rw [hz],zero]
  by_cases hh : h < r
  · rw [above _ hh]
  unfold weaken
  rw [build_p (Nat.le_refl _) (by omega) (by omega)] <;>
    simp [Nat.ne_of_gt hr,Nat.not_lt_of_ge (Nat.le_of_lt hr),Nat.pos_of_ne_zero hz]

theorem weaken_top (ha : a < P.n) (h0 : 0 < a) (hm : 0 < m) (hh : m ≤ h) :
    (P.weaken m a).top = m := by
  refine control_unique _ (.inr ?_) ?_
  · rw [weaken_n,weaken_at ha hm hh];exact Nat.ne_of_gt h0
  intro r hr
  rw [weaken_n,P.weaken_high _ hr]

theorem weaken_root (ha : a < P.n) (h0 : 0 < a) (hm : 0 < m) (hh : m ≤ h) :
    (P.weaken m a).root = a := by
  have e := weaken_top ha h0 hm hh
  have l : (P.weaken m a).Live := by unfold Live;rw [e];exact hm
  rw [l.root_eq,e,weaken_n,weaken_at ha hm hh]

theorem weaken_emb (ha : a < P.n) (hm : 0 < m) (hh : m ≤ h) (c : Chain P m P.n a) :
    Emb (P.weaken m a) P id := by
  refine ⟨rfl,Nat.le_refl _,fun h _ => h,?_⟩
  intro i hi r hr
  rw [weaken_n] at hi
  by_cases e : i < P.n ∨ r < m
  · rw [weaken_fixed _ a hi e];exact .one _ _ _
  rw [show i=P.n by omega]
  by_cases eq : r = m
  · rw [eq,weaken_at ha hm hh];exact c
  rw [weaken_high _ _ (by omega : m < r)]
  exact .zero _ _ _

theorem Marked.weaken (mp : P.Marked) (ha : a < P.n) (hm : 0 < m) (hh : m ≤ h)
    (c : Chain P m P.n a) : (P.weaken m a).Marked := by
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  apply Marked.from_drop (P := P.weaken m a) (by rw [(P.weaken_common _ _).drop];exact mp.take _) hn
  intro r hr he
  rw [weaken_n] at he ⊢
  have le : r+1 ≤ m := by
    by_cases e : m < r+1
    · exact False.elim (he (P.weaken_high a e))
    omega
  rw [P.weaken_low a le]
  apply (P.weaken_common m a).flip.path (P.lt hn _)
  rcases Nat.eq_or_lt_of_le le with e|e
  · rw [e,weaken_at ha hm hh]
    exact (mp.mono (Nat.le_refl _) c (Nat.le_of_lt le)).next (Nat.ne_of_gt ha)
  rw [P.weaken_low a e]
  exact mp _ (Nat.le_refl _) _

end BM.Table
