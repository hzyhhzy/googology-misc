import BMHeadOuter
/-! Closed block-front restoration and the complete ordinary action
with no intervening separator. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


def headRule : Rule h := fun X P a s _ _ z =>
  z = 0 ∧ ∃ G d, Head X P G d ∧ G.root = a ∧ G.top = s

theorem head_lifts : Lifts (headRule (h := h)) := by
  intro X P U V a s p q z u k m _ _ _ _ data safe _ _ lx lp slot mu mv
  obtain ⟨rfl,G,d,w,rfl,rfl⟩ := data
  obtain ⟨A,t,r,s⟩ := w.slide lx lp safe (fun _ _ e => slot.fixed e) mu mv
  exact ⟨rfl,A,d,t,r,s⟩

variable [R : Rank h]

theorem Head.term (w : Head X P G d) (k : Nat) : X.expand k ≺ʳ P := by
  induction k generalizing X P G with
  | zero =>
    obtain ⟨Q,eq,pre,low,c⟩ := w.lower_hat (by omega : 0 < 1)
    obtain ⟨g,up,_⟩ := w.last (by omega : 0 < 1) eq pre c
    have high := ((up.rank (c.mark.pump c.right d)).trans (c.right.pump_eq d).1).thenBelow low
    rw [expand_zero,←w.active.lower_drop]
    exact (X.lower.desc_take _).weak.thenBelow high
  | succ k ih =>
    obtain ⟨V,A,z,b,old⟩ := w.outer
    obtain ⟨_,j,f⟩ := (ih z).term
    rw [←w.active.after_turn]
    apply f.thenBelow
    apply w.restore (by omega : 0 < j+1)
    · rw [←w.pos.after_turn]
      exact b.expand w.pos.turn (by rw [w.pos.turn_root,w.len];omega)
        (fun _ => by rw [w.pos.turn_top];exact Nat.le_of_lt w.high) j
    rw [take_expand (by rw [b.len,turn_n,w.endX,w.len];have := w.pos.wpos;omega : X.n < V.n)]
    exact old

theorem Head.rank (w : Head X P G d) : X ≼ʳ P := .of_terms (fun k _ => w.term k)

theorem head_bound : BaseBound (headRule (h := h)) := by
  intro P Q a s p q z _ _ _ _ data
  obtain ⟨_,_,_,c,_,_⟩ := data
  exact c.rank

theorem Slot.head (slot : Slot P Q G.root G.top p q) (mp : P.Marked) (mq : Q.Marked)
    (w : Head (P.take p) (Q.take q) G d) : P ≼ʳ Q :=
  Guard.rank (W := headRule) (g := 0) ⟨slot,mp,mq,slot.ge,rfl,G,d,w,rfl,rfl⟩
    head_lifts head_bound

theorem Adjusted.closed_head (w : Adjusted P Q X Z C G d)
    (e : ¬P.Active X Z G d) (he : C.n = G.root+d*G.w) : P ≼ʳ Q := by
  obtain ⟨eq,len,_⟩ := w.closed e
  apply w.slot.head w.original.marked w.ordinaryQ.marked (d := d)
  rw [w.fresh.take_eq,len,w.beginX.take_eq,eq]
  exact w.toStage.head he

theorem Adjusted.rank (w : Adjusted P Q X Z C G d) : P ≈ʳ Q := by
  by_cases active : P.Active X Z G d
  · exact w.active_eq active
  refine ⟨?_,w.low⟩
  rcases Nat.eq_or_lt_of_le w.left with head|body
  · exact w.closed_head active head.symm
  exact w.closed_body active body

end BM.Table
