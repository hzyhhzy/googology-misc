import ParenTower
/-!
Use induction on the original rank for both the context and
the previous copies. A capped tower is strictly below the original,
even when a previous copy requires a nonempty continuation.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {Z : Table h} [R : Rank h]

def FenceIH (Z : Table h) : Prop :=
  ∀ ⦃A B⦄, A ≺ʳ Z → Fenced A B → B ≼ʳ A

theorem OuterPin.tower (w : OuterPin P a t d b) (c : Twin P Q a t) (k : Nat) (lz : P ≼ʳ Z) (ihz : FenceIH Z) :
    Q.tower (a+1) (t+1) k ≼ʳ P.tower a (t+1) k := by
  induction k generalizing P Q a d b with
  | zero =>
    rw [tower_zero,tower_zero]
    have e := c.bottom.cap_high (w.mark.take _) (Nat.lt_succ_self t) w.hh
    have hp := w.lt
    have hn := c.len
    unfold Table.cap at e ⊢
    rw [take_drop (by omega : a+1 < Q.n),take_drop hp] at e
    exact e
  | succ k ih =>
    obtain ⟨V,next,old,_⟩ := w.hybrid c
    rw [w.live.tower_succ,(c.live w.live).tower_succ]
    have small := w.live.turn_eq.1.trans lz
    have e := ih w.next next small
    have upper := (e.thenBelow (w.next.tower_below k)).thenWeak small
    rw [w.width c,show a+1+(P.w+1)=a+P.w+1+1 by omega]
    exact (ihz upper (w.retire next old k)).trans e

theorem OuterPin.upper (w : OuterPin P a t d b) (c : Twin P Q a t) (ihz : FenceIH P) : Q ≼ʳ P := by
  apply Weak.of_terms
  intro k _
  have left := (c.live w.live).tower_pre (by rw [w.roots c];have := w.outside;omega :
      Q.root ≤ a+1) (t+1) k
  exact left.desc.weak.thenBelow ((w.tower c (k+1) (Weak.refl _) ihz).thenBelow (w.tower_below _))

theorem Pin.upper (w : Pin P a t d b) (c : Twin P Q a t) (ihz : FenceIH P) : Q ≼ʳ P := by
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
    exact full.crossed w.mark hl inner w.tree w.left w.right lt (Nat.lt_succ_self _) w.hh w.high
  by_cases high : P.root = a ∧ t < P.top
  · exact (c.full (by unfold Except;omega)).high_last w.mark hl high.1 high.2
  exact (OuterPin.upper ⟨w,ext,by omega⟩ c ihz)

theorem Fenced.upper (f : Fenced P Q) : Q ≼ʳ P := by
  induction P using (Below.wellFounded h).induction generalizing Q with
  | h P ih =>
    obtain ⟨a,s,q,p,g,w⟩ := f
    rcases Nat.eq_or_lt_of_le w.fits with b|b
    · obtain ⟨_,c,_,_,e⟩ := w.exact b.symm
      exact e.upper c (fun _ _ lt v => ih _ lt v)
    apply Weak.of_terms
    intro k _
    have path := (w.openAt b).path fence_lifts.reverse k
    exact path.bound id (expand_below (by omega : 0 < P.n) k)
      (fun _ _ hj lt => ih _ lt hj)

theorem Pin.extend {p q : Nat} (w : Pin (P.take p) a t d b)
    (c : Twin (P.take p) (Q.take q) a t)
    (slot : Slot P Q a t p q) (mp : P.Marked) : P ≈ʳ Q := by
  have e : Guard fenceRule P Q a t p q 0 :=
    ⟨slot,mp,slot.flip.marked mp (c.marked w.mark),slot.ge,rfl,c,_,_,w⟩
  refine ⟨e.rank fence_lifts ?_, (w.fenced c slot mp).upper⟩
  rintro P Q a s p q g _ _ _ _ ⟨_,c,_,_,w⟩
  exact c.lower w.live (c.marked w.mark)

end BM.Table
