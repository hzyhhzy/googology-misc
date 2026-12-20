import BMCarry
/-!
For the width proof, each current column carries an original home
number and a subset of its original first-row path. Endpoints and the
original root are always present. Strict inclusion only goes forward
in the order of the columns.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q n : Nat}
  {P Q U V A B C G X Y Z O : Table h}
  {c : Nat → Nat} {F H J : Nat → Prop} {L : Nat → Nat → Prop}


def Sub (F H : Nat → Prop) := ∀ ⦃t⦄, F t → H t

theorem Sub.trans (l : Sub F H) (r : Sub H J) : Sub F J := fun _ h => r (l h)

structure Label (O : Table h) (x : Nat) (F : Nat → Prop) : Prop where
  bound : x ≤ O.n
  member : ∀ ⦃t⦄, F t → 0 < t ∧ Chain O 1 x t
  last : 0 < x → F x
  first : ∀ ⦃t⦄, 0 < t → Chain O 1 x t → O.p t 1 = 0 → F t

structure Labels (O P : Table h) (c : Nat → Nat) (L : Nat → Nat → Prop) : Prop where
  zero : c 0 = 0
  valid : ∀ ⦃i⦄, i ≤ P.n → Label O (c i) (L i)
  parent : ∀ ⦃i⦄, 0 < i → i ≤ P.n → c (P.p i 1) < c i ∧ Sub (L (P.p i 1)) (L i)
  distinct : ∀ ⦃i j⦄, i < j → j ≤ P.n → ¬Sub (L j) (L i)

namespace Labels

theorem initial (O : Table h) :
    Labels O O id (fun i t => 0 < t ∧ Chain O 1 i t) := by
  refine ⟨rfl,fun _ hi => ⟨hi,fun _ h => h,fun h => ⟨h,.refl _⟩,fun _ h c _ => ⟨h,c⟩⟩,
    fun _ hi _ => ⟨O.lt hi _,fun _ e => ⟨e.1,.step e.2⟩⟩,?_⟩
  intro i j lt _ inc
  exact Nat.not_le_of_lt lt (inc (show 0 < j ∧ Chain O 1 j j from ⟨by omega,.refl _⟩)).2.le

theorem pos (w : Labels O P c L) (hi : 0 < i) (hi' : i ≤ P.n) : 0 < c i :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (w.parent hi hi').1

theorem ancestor (w : Labels O P c L) (hi : i ≤ P.n) (path : Chain P 1 i j) :
    c j ≤ c i ∧ Sub (L j) (L i) := by
  induction path with
  | refl => exact ⟨Nat.le_refl _,fun _ h => h⟩
  | @step x y _ ih =>
    obtain ⟨le,sub⟩ := ih (Nat.le_trans (P.le _ _) hi)
    by_cases e : x = 0
    · rw [e,P.zero] at le sub;rw [e];exact ⟨le,sub⟩
    obtain ⟨lt,up⟩ := w.parent (by omega) hi
    exact ⟨Nat.le_trans le (Nat.le_of_lt lt),sub.trans up⟩

theorem below (w : Labels O P c L) (hi : i ≤ P.n) (path : Chain P 1 i j) (lt : j < i) :
    c j < c i ∧ Sub (L j) (L i) := by
  have prior := (w.ancestor (Nat.le_trans (P.le i 1) hi)
    (path.next (Nat.ne_of_gt lt))).1
  exact ⟨Nat.lt_of_le_of_lt prior (w.parent (by omega) hi).1,(w.ancestor hi path).2⟩

theorem roots (w : Labels O P c L) (hi : i ≤ P.n) (path : Chain P 1 i j) (hj : 0 < j)
    (bit : L i t) (root : O.p t 1 = 0) : L j t := by
  have hj' := Nat.le_trans path.le hi
  have pos := w.pos hj hj'
  have p := w.valid hi
  have q := w.valid hj'
  have f := (p.member ((w.ancestor hi path).2 (q.last pos))).2
  obtain ⟨ht,d⟩ := p.member bit
  apply q.first ht _ root
  by_cases l : c j < t
  · have b := ((f.squeeze d (Nat.le_of_lt l)).next (Nat.ne_of_gt l)).le
    rw [root] at b;omega
  exact d.squeeze f (by omega)

end Labels
end BM.Table
