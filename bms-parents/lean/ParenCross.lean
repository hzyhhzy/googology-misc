import ParenGroup
/-!
Deletion across a first-row crossing. For higher controllers
make a separate row-one sibling and absorb it. For a row-one
controller use the grouping argument.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat}

def groupRule : Rule h := fun P Q a s p q _ =>
  s = h ∧ q = a ∧ ∃ X Y t l f g, Grouping P Q X Y t a p l f g

theorem group_lifts : Lifts (groupRule (h := h)) := by
  intro P Q U V a s p q z u d m _ _ _ _ data safe _ _ l r slot mu mv
  obtain ⟨rfl,rfl,X,Y,t,k,f,g,w⟩ := data
  exact ⟨rfl,rfl,_,_,_,_,_,_,w.raised l r safe.le slot mu mv⟩

variable [R : Rank h]

theorem group_bound : BaseBound (groupRule (h := h)) := by
  rintro P Q a s p q z _ _ _ _ ⟨_,_,_,_,_,_,_,_,w⟩
  exact w.rank

theorem Slot.group (e : Slot P Q a h p a) (mp : P.Marked) (mq : Q.Marked)
    (endQ : a < Q.n) (top : (Q.take (a+1)).top = 1)
    (path : Desc ((Q.take (a+1)).expand l) (P.take p)) : P ≼ʳ Q := by
  have w := e.keep 1
  have len : (Q.take (a+1)).n = a+1 := Nat.min_eq_left endQ
  refine Guard.rank (W := groupRule) (g := 1)
    ⟨e,mp,mq,endQ,rfl,rfl,P.take p,Q.take (a+1),a,l,id,id,?_⟩ group_lifts group_bound
  have ha := e.left
  have hp := e.le
  refine ⟨w,mp.take _,mq.take _,?_,.id _ (by omega),fun _ _ => rfl,?_,
    mq.take _,len,top,path⟩
  · rw [take_take,Nat.min_eq_right (by omega : p ≤ p+1)]
    exact Rebase.id _ (by rw [take_n];omega)
  rw [take_take,take_take,Nat.min_eq_right ha,Nat.min_eq_right (by omega : a ≤ a+1),e.common]

include R in
theorem fall_erase (P : Table h) (hr : 0 < r) : Fall P (P.erase r) := by
  induction P using (Below.wellFounded h).induction with
  | h P ih =>
    rcases Nat.lt_or_ge P.top r with lt|ge
    · have eq : P.erase r = P := by
        apply Table.ext (A := P.erase r) (B := P) rfl
        intro i _ hi s _ _
        by_cases e : i < P.n ∨ s < r
        · exact P.erase_below hi e
        change i ≤ P.n at hi
        rw [show i=P.n by omega,P.erase_above hr (by omega),top_zero (by omega)]
      rw [eq];exact .refl _
    have hl : P.Live := by unfold Live;omega
    rw [erase_eq (Fall.lower hl).common hr
      (fun j hj => (hl.lower_low (Nat.lt_of_lt_of_le hj ge)).symm)]
    exact .step hl (ih _ ((Fall.lower hl).desc.strict hl.lower_diff.lex.ne.symm))

theorem Slot.cross (e : Slot P Q a h p a) (mp : P.Marked) (mq : Q.Marked)
    (st : (P.take p).Standard) (ha : a < p) (endQ : a < Q.n)
    (rise : P.p (a+1) 1 < Q.p (a+1) 1) : P ≈ʳ Q := by
  refine ⟨?_,e.back.toEmb.rank mp⟩
  let D := Q.take (a+1)
  have dn : D.n = a+1 := Nat.min_eq_left endQ
  have dm : D.Marked := mq.take _
  have dn1 : 0 < D.p D.n 1 := by
    rw [dn];unfold D;rw [Q.take_p (Nat.le_refl _)];omega
  have lt := e.le
  have good : Diff (P.take p) (D.erase 2) (a+1) 1 := by
    refine ⟨by omega,by rw [take_n];omega,by rw [erase_n,dn];omega,?_,?_,?_⟩
    · intro i h r
      rw [D.erase_below (by omega : i ≤ D.n) (.inl (by omega))]
      unfold D
      rw [P.take_p (by omega : i ≤ p),Q.take_p (by omega : i ≤ a+1)]
      exact common_initial e.common (by omega) _
    · intro r hr;rw [show r=0 by omega,base,base]
    rw [P.take_p ha,D.erase_below (by omega : a+1 ≤ D.n) (.inr (by omega))]
    unfold D;rw [Q.take_p (Nat.le_refl _)]
    exact rise
  have v := fall_erase D (by omega : 0 < 2)
  have mm := dm.desc v.desc
  have drive := mm.reaches st good.lex.asymm
  by_cases eq : D = D.erase 2
  · rw [←eq] at good
    have top : D.top = 1 := by
      apply control_unique
      · exact .inr (Nat.ne_of_gt dn1)
      intro r hr
      rw [eq,erase_n,D.erase_above (by omega) hr]
    exact e.group mp mq endQ top (dm.go st good.lex _ (Nat.le_refl _))
  have root : (D.erase 2).p (a+1) 1 = D.p (a+1) 1 :=
    D.erase_below (by omega) (.inr (by omega))
  have z : Sibling (D.erase 2) D a := by
    have z := v.common.prefixEq (by omega : a < D.n)
    refine ⟨z.symm,dm,⟨by rw [erase_n,dn];omega,by rw [erase_n,dn];exact .refl _⟩,
      ⟨by omega,by rw [dn];exact .refl _⟩,root,?_,v.desc,eq⟩
    intro i hi hu;rw [erase_n] at hu;omega
  have old : Pre (Q.take a) (D.erase 2) := by
    apply Pre.by_take
    rw [←v.common.prefixEq (by omega : a < D.n)]
    unfold D;rw [take_take,Nat.min_eq_right (Nat.le_succ _)]
  have slot := insert_slot old e.ge
  have front := ((D.erase 2).insert_pre Q a).take_eq
  have mu := insert_marked old e.ge mm mq
  have sv := z.rebased slot mu mq (by rw [front];exact Rebase.id _ (by rw [erase_n,dn];omega))
    (Rebase.id D (by omega)) endQ (fun _ _ => rfl)
  apply Weak.trans _ sv.1
  apply (e.trans slot.flip).desc mp mu
  rw [front];exact drive

end BM.Table
