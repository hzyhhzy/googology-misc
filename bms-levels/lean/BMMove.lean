import BMTransport
/-!
Genuine descent with both background and continuation. The conclusion
is weak since a surrounding context can absorb a strict local descent.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

def moveRule : Rule h := fun P Q a s _ _ z =>
  s = h ∧ z = 0 ∧ ∃ X Y t f g,
    Rebase X P t a f ∧ Rebase Y Q t a g ∧ X.take t = Y.take t ∧
    (∀ i, i ≤ t → f i = g i) ∧ Y.Marked ∧ Desc Y X

theorem move_lifts : Lifts (moveRule (h := h)) := by
  intro P Q U V a s p q z u d m _ _ _ _ data safe _ _ l r _ _ _
  obtain ⟨rfl,rfl,X,Y,t,f,g,b,c,old,same,my,desc⟩ := data
  exact ⟨rfl,rfl,X,Y,t,_,_,b.slide l safe.le,c.slide r safe.le,old,
    fun i hi => congrArg (move u d) (same i hi),my,desc⟩

variable [R : Rank h]

theorem move_bound : BaseBound (moveRule (h := h)) := by
  intro P Q a s p q z slot _ hm _ data
  obtain ⟨rfl,rfl,X,Y,t,f,g,b,c,old,same,my,desc⟩ := data
  exact b.transport c old slot.common same my hm desc

theorem Slot.transport (slot : Slot P Q a h p q) (mp : P.Marked) (mq : Q.Marked)
    (b : Rebase X (P.take p) t a f) (c : Rebase Y (Q.take q) t a g)
    (old : X.take t = Y.take t) (same : ∀ i, i ≤ t → f i = g i)
    (my : Y.Marked) (desc : Desc Y X) : P ≼ʳ Q :=
  Guard.rank (W := moveRule) (g := 0) ⟨slot,mp,mq,slot.ge,rfl,rfl,X,Y,t,_,_,b,c,old,same,my,desc⟩
    move_lifts move_bound

theorem Slot.desc (slot : Slot P Q a h p q) (mp : P.Marked) (mq : Q.Marked)
    (d : Desc (Q.take q) (P.take p)) : P ≼ʳ Q := by
  have hp := slot.left
  have hq := slot.right
  have := slot.le
  have := slot.ge
  apply slot.transport mp mq (Rebase.id _ (by rw [take_n];omega : a ≤ (P.take p).n))
    (Rebase.id _ (by rw [take_n];omega)) _ (fun _ _ => rfl) (mq.take _) d
  rw [take_take,take_take,Nat.min_eq_right hp,Nat.min_eq_right hq,slot.common]

omit R in
theorem Slot.emb (slot : Slot P Q a s p q)
    (ef : Emb (P.take p) (Q.take q) f) (same : ∀ i, i ≤ a → f i = i) :
    Emb P Q (retarget p q f) := by
  have hi : (Q.take q).n = q := Nat.min_eq_left slot.ge
  have hs := slot.size
  have hp := slot.le
  have hq := slot.ge
  have ez : ∀ i, i ≤ p → f i ≤ q :=
    fun _ h => Nat.le_trans (ef.size (by rw [take_n];omega)) (Nat.le_of_eq hi)
  refine ⟨by rw [retarget_old (Nat.zero_le _),ef.zero],?_,?_,?_⟩
  · rcases Nat.eq_or_lt_of_le hp with e|e
    · rw [retarget_old (Nat.le_of_eq e.symm)];exact Nat.le_trans (ez _ (by omega)) hq
    rw [retarget_new e]
    omega
  · intro i j hij _
    have z := ef.retarget_mono hp hij
    rw [hi] at z
    exact z
  intro i hi' r hr
  by_cases e : i ≤ p
  · rw [retarget_old e,retarget_old (Nat.le_trans (P.le _ _) e),←P.take_p e]
    exact (ef.extend (Q.take_pre _)).hit (by rw [take_n];omega) _
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
  have hv : 0 < v := by omega
  rw [retarget_next hv]
  apply Chain.step
  suffices retarget p q f (P.p (p+v) r) = Q.p (q+v) r by
    rw [this];exact .refl _
  rcases slot.tail hv (by omega) _ hr with ⟨eq,h⟩|⟨u,hu,ep,eq⟩
  · rw [retarget_old (Nat.le_trans h.le slot.left),same _ h.le,eq]
  rw [ep,eq,retarget_next hu]

end BM.Table
