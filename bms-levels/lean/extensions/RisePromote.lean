import RiseErase
/-! In a fork the extra left copy is obtained by projecting one strict
same-width descent. The inherited last row accounts for the extra
occurrence of the anchor when the old tail was nonempty. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


namespace Whole

theorem limits (l : Whole Q a m S (.run a (leftCount s b)))
    (w : Whole P a m (.more d b S) T)
    (syn : Tail.Sync a s p T) (e : branch s p b) :
    1 < Q.top ∧ Q.top ≤ P.top ∧ P.top ≤ d ∧ Q.top ≤ S.mass+b+1 := by
  have t := w.small
  have h : m ≤ d := w.height
  have h1 := l.legal.mass_pos
  rw [Spine.mass] at t
  rw [l.top,w.top,Tail.len_run,Spine.mass,leftCount]
  rcases syn.yes e with ⟨rfl,hT,hb⟩|⟨hs,hT,_⟩
  · rw [if_pos rfl];omega
  rw [if_neg (Nat.ne_of_gt hs)];omega

theorem hit (l : Whole Q a m S (.run a (leftCount s b)))
    (w : Whole P a m (.more d b S) T)
    (syn : Tail.Sync a s p T) (e : branch s p b) :
    Q.p Q.n Q.top = a ∧ P.lower.p P.n Q.top = a := by
  have hx := l.limits w syn e
  have hl := l.top
  have hr := w.top
  rw [Tail.len_run,leftCount] at hl
  rw [Spine.mass] at hr
  have t : S.mass < Q.top := by unfold branch at e;split at hl <;> omega
  refine ⟨?_,?_⟩
  · rw [l.leaf l.live,S.leaf_back _ _ t,Tail.run_get _ _ (by omega : 0 < Q.top-S.mass)]
    rw [if_pos (by unfold leftCount;omega : Q.top-S.mass ≤ leftCount s b)]
  rcases syn.yes e with ⟨rfl,hT,hb⟩|⟨hs,hT,eq⟩
  · rw [if_pos rfl] at hl
    have hu : P.root = a+1 := by
      rw [w.live.root_eq,w.leaf w.live,Spine.leaf,S.leaf_back _ _ (by omega : S.mass < P.top),
        T.front (by omega) (by omega)]
    rw [w.live.lower_inherit (by omega : P.top ≤ Q.top),hu]
    exact w.first.low l.live (by rw [Spine.depth];omega)
  rw [if_neg (Nat.ne_of_gt hs)] at hl
  rw [w.live.lower_parent (by omega : Q.top < P.top),w.leaf l.live,Spine.leaf,
    S.leaf_back _ _ t,T.back (by omega : b < Q.top-S.mass),
    show Q.top-S.mass-b=1 by omega,eq]

theorem initial (l : Whole Q a m S (.run a (leftCount s b)))
    (w : Whole P a m (.more d b S) T)
    (syn : Tail.Sync a s p T) (e : branch s p b) (hr : 0 < r) (ht : r < Q.top) :
    P.lower.p P.n r = move a 1 (Q.p Q.n r) := by
  have hx := l.limits w syn e
  rw [w.live.lower_parent (by omega : r < P.top)]
  by_cases hi : r ≤ S.mass
  · exact l.recent w hr hi
  apply l.cutBack w _ (by omega) (by omega)
  intro i h h'
  rw [Tail.run_get _ _ h,if_pos (by unfold leftCount;split <;> omega : i ≤ leftCount s b)]

theorem project (l : Whole Q a m S (.run a (leftCount s b)))
    (w : Whole P a m (.more d b S) T)
    (syn : Tail.Sync a s p T) (e : branch s p b) (old : P.take a = Q.take a) :
    Image Q P.lower a (d+1) (move a 1) := by
  have hs := w.size
  rw [Spine.span] at hs
  have hl := l.size
  have hx := l.limits w syn e
  have hq := l.tip
  have h0 := w.pos
  have hd : 0 < d := w.legal.1
  have ret : ∀ ⦃r⦄, r ≤ d → Chain P.lower r (a+1) a := by
    intro r hr
    exact (Fall.lower w.live).common.path (by omega)
      (w.first.path h0 hd hr)
  refine ⟨h0,l.le,by rw [move_ge l.le,w.live.lower_n];omega,fun _ _ h _ => move_mono h,
    fun _ h => move_lt h _,?_,?_⟩
  · intro r hr;rw [move_self];exact ret (by omega)
  intro i r hi hr
  by_cases he : i ≤ a
  · left
    by_cases hz : i = 0
    · subst i;rw [Q.zero];exact .refl _
    have hv := Q.lt (by omega : 0 < i) r
    rw [move_lt (by omega : Q.p i r < a),←common_initial old he,
      ←lower_old (by omega : i < P.n)]
    rcases Nat.eq_or_lt_of_le he with f|f
    · subst i;rw [move_self]
      by_cases hu : r ≤ d
      · exact (ret hu).trans (.one _ _ _)
      rw [lower_old (by omega : a < P.n),P.above_control
        (by have : P.control a < d := w.lower;omega : P.control a < r)]
      exact .zero _ _ _
    rw [move_lt f];exact .one _ _ _
  rw [move_ge (by omega : a ≤ i)]
  rcases Nat.eq_or_lt_of_le hi with hi'|hi'
  · subst i
    rw [show Q.n+1=P.n by omega]
    rcases Nat.lt_trichotomy r Q.top with u|u|u
    · left;apply Chain.step;rw [l.initial w syn e hr u];exact .refl _
    · subst r
      obtain ⟨x,y⟩ := l.hit w syn e
      exact .inr ⟨rfl,rfl,by omega,x,.step (by rw [y];exact .refl _)⟩
    left;rw [top_zero u,move_lt h0];exact .zero _ _ _
  left;apply Chain.step
  rw [lower_old (by omega : i+1 < P.n),l.body w (by omega) hi' hr]
  exact .refl _

theorem pad (l : Whole Q a m S (.run a (leftCount s b)))
    (w : Whole P a m (.more d b S) T)
    (syn : Tail.Sync a s p T) (e : branch s p b) (old : P.take a = Q.take a)
    (pre : Pre P X) :
    Pad X Q a (d+1) a := by
  have d' := Fall.lower w.live
  have hv := w.tip
  have hx := l.limits w syn e
  have hp : Twig P.lower a := by
    refine ⟨by rw [w.live.lower_n];omega,?_⟩
    apply Chain.step
    rw [w.live.lower_low (by omega : 1 < P.top),w.firstRow]
    exact d'.common.path (by omega) (w.path (by omega) (by omega) (by rw [w.size];omega))
  refine ⟨P,P.lower,_,pre,d',w.twig,hp,(lower_old hv _).symm,?_,l.project w syn e old⟩
  intro f
  exact False.elim (w.live.lower_diff.lex.ne f.symm)

end Whole
end BM.Table.Rise
