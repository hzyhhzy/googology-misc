import BMOffer
/-! With an active continuation, restore the prefix ending immediately
before its first tree. Works also for an inserted separator (empty gap). -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Mask.id (P : Table h) (s : Nat) : Mask P P s _root_.id :=
  ⟨Emb.id P,rfl,fun _ _ => rfl⟩

def offerRule : Rule h := fun P Q a s _ _ z =>
  z = 0 ∧ Q.n = a ∧ ∃ D X k f,
    D.Marked ∧ Offer D X s k ∧ Mask D Q s f ∧ Rebase X P D.n a f ∧
    Mask (X.take D.n) (P.take a) s f

theorem offer_lifts : Lifts (offerRule (h := h)) := by
  intro P Q U V a s p q z u d m _ _ _ _ data safe _ _ l r _ _ _
  obtain ⟨rfl,he,D,X,k,f,md,ofr,mask,b,e⟩ := data
  have ha := b.target
  refine ⟨rfl,by rw [r.len,he],D,X,k,_,md,ofr,mask.slide r (by rw [he];exact safe),
    b.slide l safe.le,e.slide (l.cut safe.le ha) ?_⟩
  rw [take_n,Nat.min_eq_left ha];exact safe

theorem Slot.low_same (w : Slot P Q a s p q) (he : Q.n = a) :
    SameLow (P.take a) Q s := by
  have ea : (P.take a).n = a := Nat.min_eq_left (Nat.le_trans w.left w.le)
  refine ⟨⟨ea.trans he.symm,?_⟩,?_⟩
  · intro i hi r
    rw [ea] at hi
    rw [P.take_p (Nat.le_of_lt hi),w.fixed (.inl hi)]
  intro r hr
  rw [ea,P.take_p (Nat.le_refl _),he,w.fixed (.of_le (Nat.le_refl _) hr)]

variable [R : Rank h]

theorem offer_bound : BaseBound (offerRule (h := h)) := by
  intro P Q a s p q z slot mp mq _ data
  obtain ⟨rfl,he,D,X,k,f,md,ofr,mask,b,e⟩ := data
  subst a
  exact (ofr.rank md mq mp b mask e (slot.low_same rfl)).trans
    (expand_desc (mask.live ofr.live mask.last).npos _).weak

theorem Slot.offer (slot : Slot P Q a s p a) (mp : P.Marked) (mq : Q.Marked)
    (ok : Offer (Q.take a) (P.take p) s k) : P ≼ʳ Q := by
  have e : (Q.take a).n = a := Nat.min_eq_left slot.ge
  refine Guard.rank (W := offerRule) (g := 0) ⟨slot,mp,mq,slot.ge,rfl,e,_,_,_,id,
    mq.take a,ok,.id _ _,?_,?_⟩ offer_lifts offer_bound
  · rw [e];exact .id _ (by rw [take_n];have := slot.left;have := slot.le;omega)
  rw [e];exact .id _ _

theorem Stage.restore (w : Stage Z C G d) (slot : Slot P Q G.root G.top b (Z.quotient G d).n)
    (fresh : Pre (Z.quotient G d) Q) (mp : P.Marked) (mq : Q.Marked)
    (prev : P.take b = G.take b) : P ≼ʳ Q := by
  have ha := slot.left
  rcases Nat.eq_or_lt_of_le w.left with h|h
  · have head := w.front h.symm
    have n : (Z.quotient G d).n = G.root := by rw [head,raise_n]
    have eq := fresh.take_eq
    rw [n] at slot eq
    apply slot.offer (k := G.n) mp mq
    rw [eq,prev]
    exact (w.offer h.symm (Nat.le_refl _)).restrict (by rw [n];exact ha)
  have eq : P.take G.root = Q.take G.root := by
    rw [same_pre prev ha,←fresh.small w.extent.1]
    apply take_same _ (Nat.le_of_lt w.live.lt) w.extent.1
    intro i hi r
    rw [w.body h,Z.project_past (Nat.lt_of_le_of_lt hi (w.deck h).past),
      w.prior (Nat.lt_of_le_of_lt hi w.live.lt)]
  apply (slot.reanchor (Nat.le_refl _) ha slot.right eq).desc mp mq
  rw [fresh.take_eq,prev]
  exact w.reaches.trans (G.desc_take b)

theorem Adjusted.active_eq (w : Adjusted P Q X Z C G d) (e : P.Active X Z G d) : P ≈ʳ Q :=
  ⟨w.z.restore w.slot w.fresh w.original.marked w.ordinaryQ.marked (w.desc_front e),w.low⟩

end BM.Table
