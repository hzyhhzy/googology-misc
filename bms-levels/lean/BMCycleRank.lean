import BMCycleOuter
/-! Complete rank comparison for a closed body. No prediction of the
indices needed in later recursive steps is required. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Live.after_turn (l : P.Live) (k : Nat) : P.turn.expand k = P.expand (k+1) := by
  rw [show k+1=1+k by omega,←l.expand_add];rfl

variable [R : Rank h]

theorem Cycle.restore (w : Cycle X P G d) (ht : G.root ≤ t) (s : Reserve P G t)
    (slide : Slide (P.expand k) V G.root (d*G.w) G.top)
    (prev : V.take (G.root+d*G.w) = (G.pump d).take (G.root+d*G.w)) : V ≺ʳ P := by
  have v := s.tree.pos
  have y := w.right
  have bg : G.take t = P.take t := take_same _ (by omega) (by omega)
    fun _ hi r => (w.prior (Nat.lt_of_le_of_lt hi v) r).symm
  exact s.restore w.mp w.pos w.mg w.live (by omega) ht bg slide prev

theorem Cycle.term (w : Cycle X P G d) (k : Nat) : X.expand k ≺ʳ P := by
  induction k generalizing X P G with
  | zero =>
    rcases w.supply with eq|⟨t,ht,s⟩
    · subst P
      rw [w.identity]
      exact (expand_below (w.live.pump _).npos _).thenWeak (w.live.pump_eq _).1
    apply w.restore ht s (k := 0) (by rw [expand_zero,expand_zero];exact w.early)
    rw [take_expand w.long];exact w.leading
  | succ k ih =>
    rcases w.supply with eq|⟨t,ht,s⟩
    · subst P
      rw [w.identity]
      exact (expand_below (w.live.pump _).npos _).thenWeak (w.live.pump_eq _).1
    rcases w.modes with ⟨u,c,e⟩|⟨u,c,e⟩
    · apply w.restore ht s ((w.inner u e).expand w.pos u c _)
      rw [take_expand w.long];exact w.leading
    obtain ⟨V,A,z,b,old⟩ := w.outer u c e
    obtain ⟨_,j,f⟩ := (ih z).term
    rw [←w.active.after_turn]
    apply f.thenBelow
    apply w.restore ht s (k := j+1)
    · rw [←w.pos.after_turn]
      exact b.expand w.pos.turn (by rw [w.pos.turn_root];exact Nat.le_of_lt w.left)
        (fun eq => False.elim (Nat.ne_of_lt w.left (eq.trans w.pos.turn_root))) _
    rw [take_expand (by rw [b.len,turn_n];have := w.left;omega : G.root+d*G.w < V.n)]
    exact old

theorem Cycle.rank (w : Cycle X P G d) : X ≼ʳ P := .of_terms (fun k _ => w.term k)

def cycleRule : Rule h := fun X P a s _ _ z =>
  z = 0 ∧ ∃ G d, Cycle X P G d ∧ G.root = a ∧ G.top = s

omit R in
theorem cycle_lifts : Lifts (cycleRule (h := h)) := by
  intro X P U V a s p q z u k m _ _ _ _ data safe _ _ lx lp slot mu mv
  obtain ⟨rfl,G,d,w,rfl,rfl⟩ := data
  have h1 := w.left
  have h2 := w.long
  have bg := take_same (P := X) (Q := P) G.root (by omega) (Nat.le_of_lt h1)
    fun _ hi => w.old (Nat.lt_of_le_of_lt hi h1)
  obtain ⟨A,t,r,s⟩ := w.slide lx lp safe (slot.slid_common lx lp safe bg (by omega)
    (Nat.le_of_lt h1)) mu mv
  exact ⟨rfl,A,d,t,r,s⟩

theorem cycle_bound : BaseBound (cycleRule (h := h)) := by
  intro P Q a s p q z _ _ _ _ data
  obtain ⟨_,_,_,c,_,_⟩ := data
  exact c.rank

theorem Slot.cycle (slot : Slot P Q G.root G.top p q) (mp : P.Marked) (mq : Q.Marked)
    (w : Cycle (P.take p) (Q.take q) G d) : P ≼ʳ Q :=
  Guard.rank (W := cycleRule) (g := 0) ⟨slot,mp,mq,slot.ge,rfl,G,d,w,rfl,rfl⟩
    cycle_lifts cycle_bound

theorem Adjusted.closed_body (w : Adjusted P Q X Z C G d)
    (e : ¬P.Active X Z G d) (body : G.root+d*G.w < C.n) : P ≼ʳ Q := by
  obtain ⟨eq,len,_⟩ := w.closed e
  apply w.slot.cycle w.original.marked w.ordinaryQ.marked (d := d)
  rw [w.fresh.take_eq,len,w.beginX.take_eq,eq]
  apply w.toStage.cycle body w.highRow
  intro f
  apply e
  exact .inr (.inl ⟨by rw [w.n];exact body,by rw [eq];exact f⟩)

end BM.Table
