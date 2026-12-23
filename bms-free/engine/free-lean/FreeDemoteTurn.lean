import FreeSafeTurn
/-! One aligned comparison is preserved by copying, even if the source
makes a top cut and the target makes a penultimate cut. -/
namespace BM.Table.Free.Demotion
set_option autoImplicit false
variable {r u w a b i j k s t x y d e : Nat}
variable {P Q : Table (r+1)}
variable {R C : Nat → Nat → Prop}

structure Aligned (P Q : Table (r+1)) : Prop where
  left : P.Live
  right : Q.Live
  root : P.root = Q.root
  top : P.top = Q.top ∨ (P.top = r+1 ∧ Q.top = r)

theorem Aligned.turn (h : Aligned P Q) (n : P.n = Q.n) : Aligned P.turn Q.turn := by
  have l := h.left
  have e := h.right
  refine ⟨by rw [Live,l.turn_top];exact l,by rw [Live,e.turn_top];exact e,?_,?_⟩
  · rw [l.turn_root,e.turn_root,n]
  rw [l.turn_top,e.turn_top]
  exact h.top

theorem Cert.atSeam (z : Cert P Q R C) (d : Aligned P Q) :
    Cell R C (P.seam r) (P.seam (r+1)) (Q.seam r) (Q.seam (r+1)) := by
  have hp := d.left
  have hq := d.right
  have n := z.size
  have up := hp.lt
  have uq := hq.lt
  have e := d.root
  have base := z.cell (Nat.le_of_lt up)
  have c := z.cell (Nat.le_refl P.n)
  rw [e] at base
  rw [n] at c
  simp only [seam,if_neg (Nat.not_lt.mpr P.top_le),if_neg (Nat.not_lt.mpr Q.top_le),e,n]
  rcases d.top with t|⟨t,v⟩
  · rw [t]
    by_cases g : r < Q.top
    · rw [if_pos g,if_pos g]
      have v : Q.top = r+1 := by have := Q.top_le;omega
      have u : Q.p Q.n (r+1) = Q.root := by rw [hq.root_eq,v]
      have w := z.closed (i := Q.n) (by omega)
      rw [u] at w
      have nz := hq.pos
      exact .inl ⟨w, c.resolve_right (by rintro ⟨_,h,_⟩;omega) |>.2⟩
    rw [if_neg g,if_neg g]
    exact base
  rw [t,v,if_pos (by omega : r < r+1),if_neg (Nat.lt_irrefl r)]
  have ag : Q.p Q.n (r+1) = 0 := top_zero (by omega)
  have bg : P.p Q.n (r+1) = Q.root := by rw [←n,←e,hp.root_eq,t]
  have pp := hq.pos
  have carried : 0 < P.p Q.n r → C (P.p Q.n r) Q.root := by
    rcases c with ⟨k,_⟩|⟨_,_,_,k⟩
    · omega
    rwa [bg] at k
  rcases base with ⟨v',_⟩ | ⟨j,k,m,_⟩
  · refine .inl ⟨v',fun p => ?_⟩
    have b := z.strong (carried p)
    exact z.safe.down b.1 b.2 (Nat.le_of_lt uq)
  refine .inr ⟨j,k,m,fun p => ?_⟩
  exact z.next (carried p) (by omega) (by omega)

theorem Cert.turn (z : Cert P Q R C) (d : Aligned P Q) :
    Cert P.turn Q.turn (Lift P.root P.w R) (Lift P.root P.w C) := by
  have lp := d.left
  have lq := d.right
  have n := z.size
  have b := lp.root_w
  have up := lp.lt
  have pu := lp.pos
  have u := d.root
  have w : P.w = Q.w := by rw [Table.w,Table.w,u,n]
  have le : ∀ {x y}, C x y → x ≤ y := fun h => Nat.le_of_lt (z.strong h).2
  have qm : ∀ {j}, j ≤ P.n → Q.turn.p (move P.root P.w j) (r+1) =
      move P.root P.w (Q.p j (r+1)) := by
    intro j e
    rw [u,w]
    exact high_move lq (by omega)
  refine ⟨z.row,by rw [turn_n,turn_n,n,w],by rw [u,w];exact z.safe.turn lq,?_,?_,?_,?_,?_⟩
  · intro a y l
    cases l with
    | old h v => exact ⟨.old (z.strong h).1 v,(z.strong h).2⟩
    | fresh h => exact ⟨.fresh (z.strong h).1,move_mono (z.strong h).2⟩
  · intro a y h q ne
    rcases addr lp q with v | ⟨j,_,js,rfl⟩
    · rw [turn_old v,turn_old (by omega : y < Q.n)] at ne
      rw [turn_old v]
      exact .old (z.next (h.before le (by omega)) (by omega) ne) (by
        have := P.le y (r+1);omega)
    rw [high_move lp js,qm js] at ne
    rw [high_move lp js]
    obtain ⟨a',carry,rfl⟩ := h.source le
    exact .fresh (z.next carry js (fun e => ne (congrArg _ e)))
  · intro i hi
    rcases addr lp hi with v|⟨j,_,js,rfl⟩
    · have t := Q.le i (r+1)
      rw [turn_old (by omega : i < Q.n),turn_old (by omega : Q.p i (r+1) < P.n),
        turn_old (by omega : Q.p i (r+1) < Q.n)]
      exact z.closed (Nat.le_of_lt v)
    have h := Nat.le_trans (Q.le j (r+1)) js
    rw [qm js,high_move lp h,qm h,z.closed js]
  · intro i hi s hs sr
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i P.n with v|v|v
    · rw [turn_old v,turn_old (by omega : i < Q.n)]
      exact z.low (Nat.le_of_lt v) _ hs sr
    · rw [v,lp.turn_seam,n,lq.turn_seam,seam,seam]
      have step : s < P.top ↔ s < Q.top := by rcases d.top with t|t <;> omega
      simp only [step,←n,←u]
      split
      · exact z.low (Nat.le_refl _) _ hs sr
      exact z.low (Nat.le_of_lt up) _ hs sr
    let j := i-P.w
    have hj : P.root < j := by unfold j;omega
    have js : j ≤ P.n := by unfold j;omega
    rw [show i = j+P.w by unfold j;omega,lp.turn_copy hj js,z.low js _ hs sr,u,w,
        lq.turn_copy (by omega : Q.root < j) (by omega)]
  intro i hi
  rw [turn_n] at hi
  rcases Nat.lt_trichotomy i P.n with v|v|v
  · have t := Q.le i r
    have t' := P.le i (r+1)
    simp only [turn_old v,turn_old (by omega : i < Q.n)]
    exact (z.cell (Nat.le_of_lt v)).restrict (fun m => .old m (by omega)) (fun m => .old m (by omega))
  · subst i
    simp only [lp.turn_seam]
    rw [n,lq.turn_seam,lq.turn_seam]
    refine (z.atSeam d).restrict (fun m => .old m ?_) (fun m => .old m ?_)
    · have := Q.lt lq.npos r
      have := Q.lt lq.pos r
      have := lq.lt
      unfold Table.seam;split <;> omega
    have := P.lt lp.npos (r+1)
    have := P.lt lp.pos (r+1)
    unfold Table.seam;split <;> omega
  let j := i-P.w
  have hj : P.root < j := by unfold j;omega
  have js : j ≤ P.n := by unfold j;omega
  rw [show i = j+P.w by unfold j;omega]
  rw [lp.turn_copy hj js,lp.turn_copy hj js,w,lq.turn_copy (by omega : Q.root < j) (by omega),lq.turn_copy (by omega : Q.root < j) (by omega),←u,←w]
  exact (z.cell js).map (move_lt pu _) (fun h => Nat.lt_of_lt_of_le h (move_low _ _ _))
    (fun _ m => .fresh m) (fun _ m => .fresh m)

end BM.Table.Free.Demotion
