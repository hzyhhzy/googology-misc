import BMTwig
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y Z A D : Table h}
  {f g F : Nat → Nat}

theorem Live.next_n (hl : Q.Live) (l : Nat) :
    (Q.expand l).n+1 = Q.n+l*Q.w := by
  rw [hl.expand_n]
  have := hl.npos
  omega

theorem Live.grow (hl : Q.Live) (e : i < j) : (Q.expand i).n < (Q.expand j).n := by
  rw [hl.expand_n,hl.expand_n]
  have := Nat.mul_lt_mul_of_pos_right e hl.wpos
  omega

theorem Twig.next (h : Twig Q a) (hm : Q.Marked) (hl : Q.Live)
    (use : Q.Usable a) (hk : l < k) :
    Chain (Q.expand k) 1 ((Q.expand l).n+1) (a+1) := by
  rw [hl.next_n]
  by_cases u : 1 < Q.top
  · have e := hl.head_path hm u (by omega : 0+1 ≤ l+1) hk
    rw [hl.head_succ,hl.head_succ,Nat.zero_mul,Nat.add_zero] at e
    apply e.trans
    rcases Nat.eq_or_lt_of_le h.pos with he|he
    · change a+1 = Q.n at he
      rw [he];exact .refl _
    apply Chain.step
    rw [hl.expand_seam (by omega : 0 < k),seam,if_pos u]
    exact (h.path.next (Nat.ne_of_gt he)).expand_old (Q.lt hl.npos _) _
  unfold Usable at use
  have hu := use.resolve_left u
  apply Chain.step
  rw [hl.seam_high hk (by omega : Q.top ≤ 1)]
  have v := h.path.next (by have := hl.lt;omega)
  have he : Q.p Q.n 1 = Q.root := by
    have hp : 0 < Q.top := hl
    rw [hl.root_eq,show Q.top=1 by omega]
  rw [he] at v
  exact (v.next (Nat.ne_of_gt hu)).expand_old (Nat.lt_trans (Q.lt hl.pos _) hl.lt) _

structure Sib (P Q X Y : Table h) (t a p : Nat) (f g : Nat → Nat) : Prop
    extends Slot P Q a h p a where
  mp : P.Marked
  mq : Q.Marked
  lhs : Rebase X (P.take p) t a f
  rhs : Rebase Y Q t a g
  same : ∀ i, i ≤ t → f i = g i
  data : Sibling X Y t

namespace Sib

theorem twig (e : Sib P Q X Y t a p f g) : Twig Q a :=
  e.data.y.rebase e.rhs

theorem nt (e : Sib P Q X Y t a p f g) : a < Q.n := e.twig.pos

theorem raised (e : Sib P Q X Y t a p f g)
    (x : Slide P U u d m) (y : Slide Q V u d m) (hu : u ≤ a)
    (slot : Slot U V (a+d) h (p+d) (a+d)) (mu : U.Marked) (mv : V.Marked) :
    Sib U V X Y t (a+d) (p+d) (move u d ∘ f) (move u d ∘ g) :=
  ⟨slot,mu,mv,e.lhs.slide (x.cut (Nat.le_trans hu e.left) e.le) hu,e.rhs.slide y hu,
    fun i hi => congrArg (move u d) (e.same i hi),e.data⟩

variable [R : Rank h]

theorem short (e : Sib P Q X Y t a p f g)
    (ht : t < Y.drop.n) (desc : Desc Y.drop X) : P ≼ʳ Q := by
  have x := e.data.y.pos
  have f := e.rhs.length
  rw [drop_n] at ht
  apply e.toSlot.absorb e.mp e.mq e.lhs (Z := Q.drop) (Y := Y.drop)
    (Q.take_pre _) (by rw [drop_n];omega) (by rw [drop_n];omega) _
    (e.rhs.toEmb.drop (by omega)) e.same _ (by rw [drop_n];omega)
    _ (e.data.mark.take _) desc
  · rw [drop_n,show Q.n-1+1=Q.n by omega]
    exact e.twig.path
  · intro _
    rw [e.rhs.index (by omega : 0 < 1) x]
    omega
  rw [take_drop x,e.data.old]

theorem supply (e : Sib P Q X Y t a p f g) (hl : Y.Live)
    (use : Y.Usable t) (desc : Desc (Y.expand l) X) (hk : l < k)
    (slot : Slot U (Q.expand k) a h p a) (eq : U.take p = P.take p) :
    U ≼ʳ Q.expand k := by
  have nt := e.data.y.pos
  have live := e.rhs.live hl (e.rhs.last nt)
  have tree := e.twig
  have nxt := tree.next e.mq live (use.rebase e.rhs nt hl) hk
  have early : t ≤ (Y.expand l).n := by have := Y.drop_le l;omega
  have high := live.grow hk
  have n : a < (Q.expand l).n := by
    by_cases pl : 0 < l
    · rw [live.expand_n]
      have := Nat.mul_pos pl live.wpos
      have := tree.pos
      omega
    have hy := desc
    rw [show l=0 by omega,expand_zero] at hy
    have ht := e.data.short hy
    rw [drop_n] at ht
    rw [live.expand_n]
    have := e.rhs.length
    omega
  obtain ⟨G,up,old⟩ := e.rhs.step_fit nt e.mq l
  have b : Rebase X (U.take p) t a f := eq.symm ▸ e.lhs
  have mu := slot.marked (e.mq.expand k) (by rw [eq];exact e.mp.take _)
  exact slot.absorb mu (e.mq.expand k) b (Q.expand_pre (Nat.le_of_lt hk)) n high nxt up
    (fun i hi => (e.same i hi).trans (old _ (by omega)).symm)
    (fun _ => by rw [old _ nt,e.rhs.index (by omega : 0 < 1) nt];omega) early
    (by rw [take_expand nt,e.data.old]) (e.data.mark.expand _) desc

end Sib
end BM.Table
