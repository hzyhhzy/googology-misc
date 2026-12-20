import BMCapOutside
/-!
High-row separation at an arbitrary anchor, with its protected suffix.
The protected region is allowed to end exactly at the witnessing edge.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m z : Nat} {P Q U V : Table h}
  {W : Rule h}

def reverseRule (W : Rule h) : Rule h := fun P Q a s p q g => W Q P a s q p g

theorem Lifts.reverse (lift : Lifts W) : Lifts (reverseRule W) := by
  intro P Q U V a s p q g u d m slot mp mq len data safe pm pd lp lq new mu mv
  exact lift slot.flip mq mp (by have := slot.size;omega) data safe pm pd
    lq lp new.flip mv mu

theorem Guard.reverse (w : Guard W P Q a s p q z) :
    Guard (reverseRule W) Q P a s q p z :=
  ⟨w.flip,w.markQ,w.markP,w.endP,w.witness⟩

def separateRule : Rule h := fun P Q a t _ _ g =>
  g = 0 ∧ Twin P Q a t ∧ ∃ d b, Witness P a t d b

theorem separate_lifts : Lifts (separateRule (h := h)) := by
  intro P Q U V a t p q g u v m _ _ _ _ data safe _ _ lp lq slot mu _
  obtain ⟨rfl,c,d,b,w⟩ := data
  exact ⟨rfl,c.raised_slot w.live lp lq safe slot,_,_,w.raised lp safe.le mu⟩

variable [R : Rank h]

def BaseEqual (W : Rule h) : Prop :=
  ∀ ⦃P Q a s p q g⦄, Slot P Q a s p q → P.Marked → Q.Marked → Q.n = q+g →
    W P Q a s p q g → P ≈ʳ Q

theorem Guard.equal (w : Guard W P Q a s p q z) (lift : Lifts W) (base : BaseEqual W) :
    P ≈ʳ Q := by
  refine ⟨w.rank lift ?_,w.reverse.rank lift.reverse ?_⟩
  · intro P Q a s p q g d mp mq len data
    exact (base d mp mq len data).1
  intro P Q a s p q g d mp mq len data
  exact (base d.flip mq mp (by have := d.size;omega) data).2

theorem Witness.upper (w : Witness P a t d b) (c : Twin P Q a t) : Q ≼ʳ P := by
  have hl := w.live
  rcases Nat.lt_or_ge a P.root with inner|ext
  · have full := c.full (by unfold Except;omega)
    have lt : b < P.n := by
      rcases Nat.eq_or_lt_of_le w.endB with e|e
      · have high := w.high
        rw [e] at high
        have h1 := hl.root_le w.mark (w.topB e)
        omega
      exact e
    exact full.interior w.mark hl inner w.tree w.left w.right lt (Nat.lt_succ_self _) w.hh w.high
  by_cases high : P.root = a ∧ t < P.top
  · exact (c.full (by unfold Except;omega)).high_last w.mark hl high.1 high.2
  exact (Away.upper ⟨w,ext,by omega⟩ c)

theorem Witness.equal (w : Witness P a t d b) (c : Twin P Q a t) : P ≈ʳ Q :=
  ⟨c.lower w.live (c.marked w.mark),w.upper c⟩

theorem separate_base : BaseEqual (separateRule (h := h)) := by
  rintro P Q a s p q g _ _ _ _ ⟨_,c,_,_,w⟩
  exact w.equal c

theorem Witness.extend (w : Witness (P.take p) a t d b)
    (c : Twin (P.take p) (Q.take q) a t)
    (slot : Slot P Q a t p q) (mp : P.Marked) : P ≈ʳ Q :=
  Guard.equal (W := separateRule) (z := 0)
    ⟨slot,mp,slot.flip.marked mp (c.marked w.mark),slot.ge,rfl,c,_,_,w⟩
    separate_lifts separate_base

end BM.Table
