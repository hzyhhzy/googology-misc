import FreeGuardLift
/-! Transport all the required comparisons through an aligned expansion. -/
namespace BM.Table.Free.Guard
set_option autoImplicit false
variable {h r a b i j k s : Nat} {P Q T : Table h}

theorem Reach.old (z : Reach Q r a b) (bn : b < Q.n) (l : Q.Live) :
    Reach Q.turn r a b := by
  obtain ⟨M,t,d,k⟩ := z
  let y := decide (Q.root ≤ a)
  have v : Plan Q a a false y := by
    refine ⟨?_,?_,fun _ => rfl,by simp⟩
    · intro e; simp [y,e]
    intro e
    simp [y,show ¬ Q.root ≤ a by omega]
  exact ⟨M,_,d.turn l v,by rw [Guard.old bn];exact k⟩

theorem Reach.copy (z : Reach Q r a b) (l : Q.Live) :
    Reach Q.turn r (move Q.root Q.w a) (move Q.root Q.w b) := by
  obtain ⟨M,t,d,k⟩ := z
  let x := decide (Q.root ≤ a)
  have v : Plan Q a (move Q.root Q.w a) x false := by
    refine ⟨?_,?_,?_,?_⟩
    · intro e; simp [x,e]
    · intro e; simp [x,show ¬ Q.root ≤ a by omega]
    · intro e
      have t : a < Q.root := Nat.lt_of_not_ge (fun g => by simp [x,g] at e)
      exact move_lt t _
    intro e
    exact move_ge (of_decide_eq_true e) _
  exact ⟨M,_,d.turn l v,by rw [at_move d l v];exact k⟩

def Link (Q : Table h) (r a b : Nat) : Prop := a = 0 ∨ a = b ∨ Reach Q r a b

theorem Link.le (z : Link Q r a b) : a ≤ b := by
  rcases z with e|e|v
  · omega
  · omega
  exact v.le

theorem Link.trim (z : Link Q r a b) (bn : b < T.n) (size : T.n ≤ Q.n)
    (before : ∀ {i}, i < T.n → ∀ s, T.p i s = Q.p i s)
    (last : r < T.top → ∀ s, T.p T.n s = Q.p T.n s)
    (top : r < T.top → T.n = Q.n → r < Q.top) :
    Link T r a b := by
  rcases z with e|e|v
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (v.trim bn size before last top))

theorem Link.old (z : Link Q r a b) (bn : b < Q.n) (l : Q.Live) :
    Link Q.turn r a b := by
  rcases z with e|e|v
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (v.old bn l))

theorem Link.copy (z : Link Q r a b) (l : Q.Live) :
    Link Q.turn r (move Q.root Q.w a) (move Q.root Q.w b) := by
  rcases z with e|e|v
  · exact .inl (by rw [e,move_lt l.pos])
  · exact .inr (.inl (congrArg _ e))
  exact .inr (.inr (v.copy l))

structure Cert (P Q : Table h) (r : Nat) : Prop where
  pos : 0 < r
  size : P.n = Q.n
  same : ∀ {i}, i ≤ P.n → ∀ s, 0 < s → s ≠ r → P.p i s = Q.p i s
  link : ∀ {i}, i ≤ P.n → Link Q r (P.p i r) (Q.p i r)

structure Aligned (P Q : Table h) : Prop where
  left : P.Live
  right : Q.Live
  root : P.root = Q.root
  top : P.top = Q.top

theorem Aligned.turn (v : Aligned P Q) (n : P.n = Q.n) : Aligned P.turn Q.turn := by
  have l := v.left
  have e := v.right
  exact ⟨by rw [Live,l.turn_top];exact l,by rw [Live,e.turn_top];exact e,
    by rw [l.turn_root,e.turn_root,n],by rw [l.turn_top,e.turn_top,v.top]⟩

theorem Cert.drop (z : Cert P Q r) : Cert P.drop Q.drop r := by
  have h := z.size
  refine ⟨z.pos,by simp [h],?_,?_⟩
  · intro i hi s hs ne
    by_cases k : 0 < i
    · rw [drop_n] at hi
      rw [drop_p (by omega : i < P.n),drop_p (by omega : i < Q.n)]
      exact z.same (by omega) s hs ne
    simp [show i = 0 by omega]
  intro i hi
  by_cases k : 0 < i
  · rw [drop_n] at hi
    have b := Q.lt k r
    rw [drop_p (by omega : i < P.n),drop_p (by omega : i < Q.n)]
    have d := Q.drop_n
    exact (z.link (by omega : i ≤ P.n)).trim (by omega) (by omega)
      (fun v => drop_p (by omega)) (fun _ => drop_p (by omega)) (by omega)
  exact .inl (by simp [show i = 0 by omega])

theorem Cert.turn (z : Cert P Q r) (d : Aligned P Q) : Cert P.turn Q.turn r := by
  have lp := d.left
  have lq := d.right
  have n := z.size
  have e := lp.root_w
  have a := lp.lt
  have u := d.root
  have w : P.w = Q.w := by rw [Table.w,Table.w,u,n]
  refine ⟨z.pos,by rw [turn_n,turn_n,n,w],?_,?_⟩
  · intro i hi s hs ne
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i P.n with v|v|v
    · rw [turn_old v,turn_old (by omega : i < Q.n)]
      exact z.same (Nat.le_of_lt v) s hs ne
    · rw [v,lp.turn_seam,n,lq.turn_seam,Table.seam,Table.seam,d.top,←n,←u]
      split
      · exact z.same (Nat.le_refl _) s hs ne
      exact z.same (Nat.le_of_lt a) s hs ne
    let j := i-P.w
    have hj : P.root < j := by unfold j;omega
    have js : j ≤ P.n := by unfold j;omega
    rw [show i = j+P.w by unfold j;omega,lp.turn_copy hj js,z.same js s hs ne,u,w,
        lq.turn_copy (by omega : Q.root < j) (by omega)]
  intro i hi
  rw [turn_n] at hi
  rcases Nat.lt_trichotomy i P.n with v|v|v
  · rw [turn_old v,turn_old (by omega : i < Q.n)]
    exact (z.link (Nat.le_of_lt v)).old (by have := Q.le i r;omega) lq
  · rw [v,lp.turn_seam,n,lq.turn_seam,Table.seam,Table.seam,d.top,←n,←u]
    split
    · exact (z.link (Nat.le_refl _)).old (by rw [n];exact Q.lt lq.npos r) lq
    exact (z.link (Nat.le_of_lt a)).old (by have := Q.le P.root r;omega) lq
  let j := i-P.w
  have hj : P.root < j := by unfold j;omega
  have js : j ≤ P.n := by unfold j;omega
  rw [show i = j+P.w by unfold j;omega,lp.turn_copy hj js,w,u,
      lq.turn_copy (by omega : Q.root < j) (by omega),←u,←w]
  have v := (z.link js).copy lq
  rw [←w,←u] at v
  exact v

theorem Cert.expand (z : Cert P Q r) (d : Aligned P Q) (k : Nat) :
    Cert (P.expand k) (Q.expand k) r := by
  rw [d.left.expand,d.right.expand]
  have pump : ∀ n, Cert (P.pump n) (Q.pump n) r ∧ Aligned (P.pump n) (Q.pump n) := by
    intro n
    induction n with
    | zero => exact ⟨z,d⟩
    | succ n ih => exact ⟨ih.1.turn ih.2,ih.2.turn ih.1.size⟩
  exact (pump k).1.drop

end BM.Table.Free.Guard
