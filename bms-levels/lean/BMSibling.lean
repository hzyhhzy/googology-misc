import BMSupply
/-!
Sibling absorption. When the final controller cuts before the tree, the
hybrid is taken in reverse order. First insert the old copy using the
still untouched continuation, then recurse in the shifted copy.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

def siblingRule : Rule h := fun P Q a s p q _ =>
  s = h ∧ q = a ∧ ∃ X Y t f g, Sib P Q X Y t a p f g

theorem sibling_lifts : Lifts (siblingRule (h := h)) := by
  intro P Q U V a s p q z u d m _ _ _ _ data safe _ _ l r slot mu mv
  obtain ⟨rfl,rfl,X,Y,t,f,g,w⟩ := data
  exact ⟨rfl,rfl,_,_,_,_,_,w.raised l r safe.le slot mu mv⟩

variable [R : Rank h]

theorem Sib.follow (e : Sib P Q X Y t a p f g) (hl : Y.Live)
    (use : Y.Usable t) (desc : Desc (Y.expand l) X) (k : Nat) :
    P.expand k ≼ʳ Q.expand (k+l+1) := by
  induction k generalizing P Q f g a p with
  | zero =>
    have a0 := e.toSlot.drop e.nt
    have ext := Q.expand_pre (by omega : 0 ≤ 0+l+1)
    rw [expand_zero] at ext
    obtain ⟨U,w,pre,eq⟩ := a0.appended ext
    rw [expand_zero]
    have := e.nt
    have := e.size
    rw [take_drop (by omega : p < P.n)] at eq
    exact pre.desc.weak.trans (e.supply hl use desc (by omega) w eq)
  | succ k ih =>
    have hq := e.rhs.live hl (e.rhs.last e.data.y.pos)
    have hp := e.live e.nt hq
    have ha := e.nt
    have hs := e.size
    have ep : p < P.n := by omega
    by_cases cut : a < Q.root
    · have w := e.toSlot.exp_inside ha hq cut (k+1+l+1)
      exact (P.expand_desc_expand (by omega : k+1 ≤ k+1+l+1)).weak.trans
        (e.supply hl use desc (by omega) w (take_expand ep _))
    have root := e.roots ha hq
    have hu : P.root ≤ a := by
      have f := root.symm.same (by omega)
      omega
    have o := e.flip.outer ep hp e.mp (Nat.le_trans hu e.left)
    have d := e.raised (hp.slide e.mp) o.slide hu o.second.flip
      (e.mp.turn hp) (o.marked e.mq)
    have shifted := ih d
    have inQ : a < Q.turn.root := by rw [hq.turn_root];omega
    have w := o.first.flip.exp_inside (by rw [turn_n];omega) hq.turn inQ (k+l+1)
    have es : ((Q.blend P).expand (k+l+1)).take p = P.take p := by
      rw [take_expand (Nat.lt_trans ep o.short)]
      exact take_same _ (by have := o.short;omega) (by omega) fun _ hi => o.old (by omega)
    have eq : ∀ n, Q.turn.expand n = Q.expand (1+n) :=
      fun n => hq.expand_add 1 n
    rw [eq,show 1+(k+l+1)=k+1+l+1 by omega] at w
    have old := e.supply hl use desc (by omega : l < k+1+l+1) w es
    rw [show k+1=1+k by omega,←hp.expand_add]
    rw [show 1+k=k+1 by omega]
    exact shifted.trans old

theorem Sib.rank (e : Sib P Q X Y t a p f g) : P ≼ʳ Q := by
  rcases e.data.supply with ⟨ht,d⟩|⟨hl,use,l,_,desc⟩
  · exact e.short ht d
  apply Weak.of_terms
  intro k _
  exact (e.follow hl use desc k).thenBelow (expand_below (by have := e.nt;omega) _)

theorem sibling_bound : BaseBound (siblingRule (h := h)) := by
  rintro P Q a s p q z _ _ _ _ ⟨_,_,_,_,_,_,_,w⟩
  exact w.rank

theorem Sibling.absorb (w : Sibling (P.take p) (Q.take b) a)
    (slot : Slot P Q a h p a) (mq : Q.Marked) (hb : b ≤ Q.n) : P ≈ʳ Q := by
  have hy := w.y.pos
  rw [take_n] at hy
  have hp := w.x.pos
  rw [take_n] at hp
  have hg := slot.size
  have mp := slot.marked mq (w.mark.desc w.desc)
  have nt : a+(b-a)=b := by omega
  refine ⟨Guard.rank (W := siblingRule)
    (g := b-a) ⟨slot,mp,mq,by omega,rfl,rfl,P.take p,Q.take b,a,id,id,?_⟩ sibling_lifts sibling_bound,
    slot.back.toEmb.rank mp⟩
  rw [nt]
  have f := slot.keep (b-a)
  rw [nt] at f
  refine ⟨f,mp.take _,mq.take _,?_,Rebase.id _ (Nat.le_of_lt w.y.pos),fun _ _ => rfl,w⟩
  rw [take_take,Nat.min_eq_right (by omega : p ≤ p+(b-a))]
  exact Rebase.id _ (Nat.le_of_lt w.x.pos)

end BM.Table
