import ParenTouch
import ParenGap
import BMActive
/-!
A strictly larger replacement at a, agreeing through row s-1,
can take the place of an entire standard prefix. Later references
to a are allowed up to and including row s.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {U V : Table h} {f : Nat → Nat}

theorem Mask.slide_row (w : Mask P Q (s-1) f) (e : Slide Q U u d m)
    (ok : Safe Q.n s m u) : Mask P U (s-1) (move u d ∘ f) := by
  have hu := e.le
  refine ⟨w.toEmb.comp e.emb,by rw [Function.comp_apply,w.last,move_ge hu,e.len],?_⟩
  intro r hr
  rw [e.len,e.row hu (Nat.le_refl _) (by
    intro h; have := ok.limit e.pos h.symm;omega),w.exact hr]
  rfl

def grantRule : Rule h := fun P Q a s _ _ z =>
  z = 0 ∧ Q.n = a ∧ ∃ D X k f,
    D.Marked ∧ Offer D X (s-1) k ∧ Mask D Q (s-1) f ∧ Rebase X P D.n a f ∧
    Mask (X.take D.n) (P.take a) (s-1) f

theorem grant_lifts : StableRule (grantRule (h := h)) := by
  intro P Q U V a s p q z u d m _ _ _ _ data safe _ _ l r _ _ _
  obtain ⟨rfl,he,D,X,k,f,md,ofr,mask,b,e⟩ := data
  have ha := b.target
  refine ⟨rfl,by rw [r.len,he],D,X,k,_,md,ofr,mask.slide_row r (by rw [he];exact safe),
    b.slide l safe.le,e.slide_row (l.cut safe.le ha) ?_⟩
  rw [take_n,Nat.min_eq_left ha];exact safe

theorem Hinge.low_same (w : Hinge P Q a s p q) (he : Q.n = a) :
    SameLow (P.take a) Q (s-1) := by
  have ea : (P.take a).n = a := Nat.min_eq_left (Nat.le_trans w.left w.le)
  refine ⟨⟨ea.trans he.symm,?_⟩,?_⟩
  · intro i hi r
    rw [ea] at hi
    rw [P.take_p (Nat.le_of_lt hi),w.fixed (.inl hi)]
  intro r hr
  rw [ea,P.take_p (Nat.le_refl _),he,w.fixed (.of_le (Nat.le_refl _) hr)]

variable [R : Rank h]

theorem grant_bound : JointBound (grantRule (h := h)) := by
  intro P Q a s p q z slot mp mq _ data
  obtain ⟨rfl,he,D,X,k,f,md,ofr,mask,b,e⟩ := data
  subst a
  exact (ofr.rank md mq mp b mask e (slot.low_same rfl)).trans
    (expand_desc (mask.live ofr.live mask.last).npos _).weak

theorem Hinge.offer (slot : Hinge P Q a s p a) (mp : P.Marked) (mq : Q.Marked)
    (ok : Offer (Q.take a) (P.take p) (s-1) k) : P ≼ʳ Q := by
  have e : (Q.take a).n = a := Nat.min_eq_left slot.ge
  refine Joint.rank (W := grantRule) (g := 0) ⟨slot,mp,mq,slot.ge,rfl,e,_,_,_,id,
    mq.take a,ok,.id _ _,?_,?_⟩ grant_lifts grant_bound
  · rw [e];exact .id _ (by rw [take_n];have := slot.left;have := slot.le;omega)
  rw [e];exact .id _ _

include R in
theorem Marked.offer (mp : P.Marked) (st : X.Standard) (ha : P.n ≤ X.n)
    (strict : X.take P.n ≺ₗ P) (same : SameLow (X.take P.n) P s) :
    Offer P X s X.n := by
  induction P using (Below.wellFounded h).induction with
  | h P ih =>
    have len : (X.take P.n).n = P.n := Nat.min_eq_left ha
    obtain ⟨i,r,d⟩ : ∃ i r, Diff (X.take P.n) P i r := ⟨_,_,strict.difference (Nat.le_of_eq len.symm)⟩
    have e : i = P.n := by
      rcases Nat.eq_or_lt_of_le d.right with eq|lt
      · exact eq
      exact False.elim ((Nat.ne_of_lt d.lt) (same.past (by omega) _))
    subst i
    have ht : s < P.top := by
      have := d.top_le
      by_cases hr : r ≤ s
      · have y := same.low hr;rw [len] at y
        exact False.elim ((Nat.ne_of_lt d.lt) y)
      omega
    have live := d.live
    have lex := (d.leftExt (X.take_pre _)).lex
    have desc := mp.go st lex X.n (Nat.le_refl _)
    have big := live.lower_pre (show 0 < X.n by have := live.npos;omega)
    rcases lex_total (X.take P.n) P.lower with lt|eq|lt
    · refine .lower ht (ih _ ((Fall.lower live).desc.strict live.lower_diff.lex.ne.symm)
        mp.lower_table (by rw [live.lower_n];exact ha) ?_ ?_)
      · rw [live.lower_n];exact lt
      rw [live.lower_n]
      exact same.trans (live.low_common ht).flip
    · exact .direct ht (by have := live.npos;omega) eq desc
    have d := lt.difference (by rw [live.lower_n,len];omega)
    exact False.elim (desc.noLess ((d.leftExt big).rightExt (X.take_pre _)).lex)

theorem Hinge.replace (slot : Hinge P Q a s p a) (mp : P.Marked) (mq : Q.Marked)
    (st : (P.take p).Standard) (diff : Diff P Q a r) : P ≼ʳ Q := by
  have hq : (Q.take a).n = a := Nat.min_eq_left slot.ge
  have hp : (P.take p).n = p := Nat.min_eq_left slot.le
  have ha := slot.left
  apply slot.offer mp mq
  apply (mq.take a).offer st (by omega)
  · rw [hq,take_take,Nat.min_eq_right ha]
    exact ((diff.leftPre (P.take_pre _) (by rw [take_n];have := slot.le;omega)).rightPre
      (Q.take_pre _) (by omega)).lex
  rw [hq]
  exact (slot.keep 0).low_same hq

end BM.Table
