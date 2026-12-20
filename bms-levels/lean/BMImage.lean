import BMWeaken
/-!
Ancestor transport with one possible exception: when the projected
last edge controls at a low row, it can point to the old anchor
rather than its image. Rejoin handles this exceptional controller.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q A B C G X Y : Table h}
  {f g : Nat → Nat}

structure Image (P Q : Table h) (a s : Nat) (f : Nat → Nat) : Prop where
  pos : 0 < a
  anchor : a ≤ P.n
  last : f P.n = Q.n
  mono : ∀ ⦃i j⦄, i < j → j ≤ P.n → f i < f j
  old : ∀ ⦃i⦄, i < a → f i = i
  touch : ∀ ⦃r⦄, r < s → Chain Q r (f a) a
  edge : ∀ ⦃i r⦄, i ≤ P.n → 0 < r →
    Chain Q r (f i) (f (P.p i r)) ∨
    i = P.n ∧ r = P.top ∧ r < s ∧ P.p i r = a ∧ Chain Q r (f i) a

namespace Image

theorem size (w : Image P Q a s f) (hi : i ≤ P.n) : f i ≤ Q.n := by
  rcases Nat.eq_or_lt_of_le hi with h|h
  · rw [h,w.last];exact Nat.le_refl _
  rw [←w.last];exact Nat.le_of_lt (w.mono h (Nat.le_refl _))

theorem tall (w : Image P Q a s f) (hi : i ≤ P.n) : i ≤ f i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (w.mono (Nat.lt_succ_self i) hi)

theorem reg (w : Image P Q a s f) (hi : i ≤ P.n) (hr : 0 < r)
    (e : i = P.n → r = P.top → r < s → P.p i r ≠ a) :
    Chain Q r (f i) (f (P.p i r)) := by
  rcases w.edge hi hr with c|⟨a,b,d,e',_⟩
  · exact c
  exact False.elim (e a b d e')

theorem plain (w : Image P Q a s f)
    (e : ¬(P.Live ∧ P.top < s ∧ P.root = a)) : Emb P Q f := by
  refine ⟨w.old w.pos,Nat.le_of_eq w.last,fun h h' => w.mono h h',?_⟩
  intro i hi r hr
  apply w.reg hi hr
  intro hi' ht hs he
  subst i;subst r
  have l : P.Live := hr
  exact e ⟨l,hs,l.root_eq.trans he⟩

theorem before (w : Image P Q a s f) : Emb P.drop Q.drop f := by
  have ha := w.anchor
  have hp := w.pos
  have he : P.drop.n < P.n := by rw [drop_n];omega
  have lt : f P.drop.n < Q.n := by rw [←w.last];exact w.mono he (Nat.le_refl _)
  refine ⟨w.old hp,by rw [Q.drop_n];omega,fun h h' => w.mono h
    (Nat.le_trans h' (Nat.le_of_lt he)),?_⟩
  intro i hi r hr
  have h1 := Nat.lt_of_le_of_lt hi he
  have h2 : f i < Q.n := by rw [←w.last];exact w.mono h1 (Nat.le_refl _)
  rw [drop_p h1]
  exact (w.reg (Nat.le_of_lt h1) hr (by omega)).cut (Q.take_pre _) (by rw [Q.drop_n];omega)

theorem ex_rank [R : Rank h] (w : Image P Q a s f) (mq : Q.Marked)
    (l : P.Live) (ht : P.top < s) (e : P.root = a) : P ≼ʳ Q := by
  have hn : a < P.n := by rw [←e];exact l.lt
  have hy : a < Q.n := by have := w.tall (Nat.le_refl _);rw [←w.last];omega
  have hm := P.top_le
  have c : Chain Q P.top Q.n a := by
    rw [←w.last]
    rcases w.edge (Nat.le_refl _) l with h|h
    · rw [←l.root_eq,e] at h
      exact h.trans (w.touch ht)
    exact h.2.2.2.2
  have h0 := w.pos
  have q := Q.weaken_common P.top a
  have top := weaken_top hy h0 l hm
  have root := weaken_root hy h0 l hm
  have r : Rejoin P (Q.weaken P.top a) f := by
    refine ⟨l,by unfold Live;rw [top];exact l,top.symm,by rw [q.drop];exact w.before,
      w.last,?_,?_,?_,?_⟩
    · intro i hi
      rw [e] at hi
      rw [root,w.old hi];exact hi
    · rw [root,e];exact w.tall w.anchor
    · intro r _ hr
      rw [root,e]
      exact q.flip.path (by rw [←w.last];exact w.mono hn (Nat.le_refl _))
        (w.touch (Nat.lt_trans hr ht))
    intro r hr ht'
    rw [weaken_n,Q.weaken_low _ ht']
    apply q.flip.path (Q.lt (by omega) _)
    have d := w.reg (Nat.le_refl _) hr (by omega)
    rw [w.last] at d
    exact d.next (Nat.ne_of_gt (by rw [← w.last];exact w.mono (P.lt l.npos _) (Nat.le_refl _)))
  exact (r.rank (mq.weaken hy l hm c)).trans ((weaken_emb hy l hm c).rank mq)

theorem rank [R : Rank h] (w : Image P Q a s f) (mq : Q.Marked) : P ≼ʳ Q := by
  by_cases e : P.Live ∧ P.top < s ∧ P.root = a
  · exact w.ex_rank mq e.1 e.2.1 e.2.2
  exact (w.plain e).rank mq

end Image

theorem Slide.image (w : Slide P Q a d s) : Image P Q a s (move a d) := by
  refine ⟨w.pos,w.le,by rw [move_ge w.le,w.len],fun _ _ h _ => move_mono h,
    fun _ hi => move_lt hi _,?_,fun _ _ hi hr => .inl (w.emb.edge hi _ hr)⟩
  intro r hr;rw [move_self];exact w.low hr

end BM.Table
