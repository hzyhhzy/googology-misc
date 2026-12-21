import BMIntrinsic
/-!
After a marked first-row cut a period may contain a forest.
When the current stream stops, change the two heads to the next
pair of siblings. Their exterior addresses agree. The translated
comparison is unchanged because the earlier prefix is ordinary.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Diff.over_period (e : Diff P Q (b+t) s) (g : Q.Good)
    (pair : Pair P r a b) (tie : Tie P r a b)
    (ht : 0 < t) (fit : a+t ≤ b)
    (rep : ∀ u, 0 < u → u ≤ t → ∀ j, 0 < j →
      P.p (b+u) j = move a (b-a) (P.p (a+u) j)) : False := by
  induction t using Nat.strongRecOn generalizing r a b with
  | ind t ih =>
    have ha := pair.pos
    have hab := pair.lt
    have left := e.left
    have right := e.right
    by_cases st : Q.Stream b t
    · exact e.obstruct g.order (Nat.zero_le _) pair tie ht st rep
    have esc : ∃ u, 0 < u ∧ u ≤ t ∧ Q.p (b+u) 1 < b := by
      apply Classical.byContradiction
      intro neg
      apply st
      exact fun u hu ht' => Nat.le_of_not_lt (fun lt => neg ⟨u,hu,ht',lt⟩)
    obtain ⟨u,hu,hu',escape⟩ := esc
    have small : P.p (b+u) 1 < b := by
      rcases Nat.eq_or_lt_of_le hu' with et|et
      · subst u
        rcases Nat.eq_or_lt_of_le e.rpos with eq|eq
        · exact Nat.lt_trans (show P.p (b+t) 1 < Q.p (b+t) 1 by subst s;exact e.lt) escape
        rw [e.rows _ eq];exact escape
      rw [e.cols _ (by omega : b+u < b+t)];exact escape
    have low : P.p (a+u) 1 < a := by
      rw [rep u hu hu' 1 (by omega)] at small
      unfold move at small
      split at small <;> omega
    have oq : Q.p (a+u) 1 < a := by
      rw [← e.cols _ (by omega : a+u < b+t)]
      exact low
    have same (j : Nat) (hj : 0 < j) : P.p (b+u) j = P.p (a+u) j := by
      rw [rep u hu hu' j hj]
      apply move_lt
      rw [e.cols _ (by omega : a+u < b+t)]
      exact Nat.lt_of_le_of_lt (g.ordinary.marked.row_le (by omega) hj) oq
    by_cases last : u = t
    · subst u
      have h := e.sibling g (by omega : 0 < a+t) (by omega) same
      obtain _|r := r
      · have f : Q.p b 1 < a := by
          rw [←e.cols b (by omega),tie 1 (by omega)]
          exact P.lt ha _
        exact Nat.not_le_of_lt escape (g.ordinary.over right (by omega) (by omega))
      have c : Chain Q 1 b a := g.ordinary.marked.mono (by omega)
        (pair.path.same (fun _ _ hj => (e.cols _ (by omega) _).symm)) (by omega)
      exact Nat.not_le_of_lt oq (g.ordinary.inside (by omega) c (by omega) fit)
    have p : Pair P 0 (a+u) (b+u) :=
      ⟨by have := pair.row;omega,by omega,by omega,by omega,.base _ (by omega),
        (same 1 (by omega)).symm⟩
    have f : Diff P Q (b+u+(t-u)) s := by rw [show b+u+(t-u) = b+t by omega]; exact e
    apply ih (t-u) (by omega) f p (fun j hj => same j hj) (by omega) (by omega)
    intro v hv hv' j hj
    rw [Nat.add_assoc,Nat.add_assoc,rep (u+v) (by omega) (by omega) j hj,
      show b+u-(a+u) = b-a by omega]
    rw [e.cols _ (by omega : a+(u+v) < b+t)]
    by_cases above : a ≤ Q.p (a+(u+v)) j
    · have inside : a+u ≤ Q.p (a+(u+v)) j := by
        by_cases bad : Q.p (a+(u+v)) j < a+u
        · have c := g.ordinary.marked.first (by omega : a+(u+v) ≤ Q.n) hj
          have := g.ordinary.inside (by omega) c bad (by omega)
          omega
        omega
      rw [move_ge above,move_ge inside]
    rw [move_lt (by omega : Q.p (a+(u+v)) j < a),
      move_lt (by omega : Q.p (a+(u+v)) j < a+u)]

theorem Live.noMarkedExtension (hl : P.Live) (o : P.Marked) (g : Q.Good)
    (e : Diff (P.expand k) Q (P.root+(i+1)*P.w+t) s)
    (hi : i+1 ≤ k) (ht : 0 < t) (hw : t ≤ P.w) : False := by
  have hm : 0 < P.top := hl
  have ht' : P.top-1 < P.top := by omega
  have a := hl.pos
  have ab := hl.block_lt hl.lt (Nat.le_refl _) (show i < i+1 by omega)
  have left := hl.bound_copy hl.lt hi
  have tie : (P.expand k).Tie (P.top-1) (P.root+i*P.w) (P.root+(i+1)*P.w) := by
    intro j hj
    rw [hl.expand_head hi (by omega : P.top ≤ j),
      hl.expand_head (by omega : i ≤ k) (by omega : P.top ≤ j)]
  have p : (P.expand k).Pair (P.top-1) (P.root+i*P.w) (P.root+(i+1)*P.w) := by
    refine ⟨by have := P.top_le; omega, by omega,ab,left,
      hl.head_path o ht' (by omega) hi,?_⟩
    exact (tie _ (by omega)).symm
  apply e.over_period g p tie ht (by rw [Nat.succ_mul];omega)
  intro u hu hu' j _
  exact hl.period (by omega) hu (by have := e.left; omega) _

theorem Live.noMarkedLater (hl : P.Live) (o : P.Marked) (g : Q.Good)
    (e : Diff (P.expand k) Q x s) (hx : P.n < x) : False := by
  have := hl.lt
  obtain ⟨i,b,hi,hb,hb',he⟩ := hl.block (by omega : P.root ≤ x-1)
    (by have := e.left; omega : x-1 ≤ (P.expand k).n)
  obtain _|i := i
  · simp only [Nat.zero_mul,Nat.add_zero] at he
    omega
  let t := b+1-P.root
  have ee : x = P.root+(i+1)*P.w+t := by unfold t; omega
  rw [ee] at e
  exact hl.noMarkedExtension o g e hi (by unfold t; omega) (by unfold t; have := hl.root_w; omega)

end BM.Table
