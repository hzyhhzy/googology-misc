import BMCover
/-!
An ancestor embedding suffices if the SOURCE is marked.
The image of its low route to the cut repairs a crossing in the target.
The target may have arbitrary backwards addresses. The index arithmetic
is shared with the turn in BMEmbed from bms-levels.
-/
namespace BM.Table.Free.MarkedSource
open Emb
set_option autoImplicit false
variable {h i j r : Nat} {A B : Table h} {f : Nat → Nat}

/-- Only the last column of the aligned destination needs a route
to its own cut in each lower row. -/
theorem bridge (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked)
    (hr : r < B.top) : Chain B r (B.p B.n r) B.root := by
  have c := a.next (Nat.le_refl _) r
  rw [he] at c
  rw [← hu]
  exact c.trans (a.path (A.le _ _) (hl.root_chain hm (by omega)))

theorem moved (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked)
    (hi : i ≤ B.n) (r : Nat) :
    Chain B.turn r (move B.root B.w i) (move B.root B.w (B.p i r)) := by
  have l := a.live hl he
  rcases Nat.lt_trichotomy i B.root with lt|eq|gt
  · rw [move_lt lt,move_lt (Nat.lt_of_le_of_lt (B.le _ _) lt)]
    exact (Chain.one B r i).turn_old (Nat.lt_trans lt l.lt)
  · subst i
    rw [move_self,l.root_w,move_lt (B.lt l.pos _)]
    apply Chain.step
    rw [l.turn_seam,seam]
    split
    · rename_i hr
      exact ((bridge a hl he ht hu hm hr).trans (Chain.one B r B.root)).turn_old
        (B.lt l.npos _)
    exact .refl _
  rw [move_ge (Nat.le_of_lt gt)]
  apply Chain.step
  rw [l.turn_copy gt hi]
  exact .refl _

theorem turn (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked) :
    Emb A.turn B.turn (extendTurn A B f) ∧ extendTurn A B f A.turn.n = B.turn.n ∧
    extendTurn A B f A.turn.root = B.turn.root := by
  have hb := a.live hl he
  let F := extendTurn A B f
  have hn := hl.npos
  have hW := hl.root_w
  have hW' := hb.root_w
  have hs : F A.n = B.n := by
    unfold F extendTurn
    rw [if_neg (Nat.lt_irrefl _),show A.n-A.w=A.root by omega,hu,hW']
  have hn' : F A.turn.n = B.turn.n := by
    simp [F,extendTurn,he,show ¬A.n+A.w<A.n by omega]
  have ho : ∀ i, i < A.n → F i = f i := fun i hi => if_pos hi
  have hnew : ∀ i, A.n ≤ i → F i = f (i-A.w) + B.w :=
    fun _ hi => if_neg (Nat.not_lt.mpr hi)
  have shift : ∀ j, j ≤ A.n → F (move A.root A.w j) = move B.root B.w (f j) := by
    intro j hj
    by_cases hlt : j < A.root
    · have hj' := a.mono hlt (Nat.le_of_lt hl.lt)
      rw [hu] at hj'
      rw [move_lt hlt,ho _ (Nat.lt_trans hlt hl.lt),move_lt hj']
    have hj' := a.weak (by omega : A.root ≤ j) hj
    rw [hu] at hj'
    rw [move_ge (by omega : A.root ≤ j),hnew _ (by omega),Nat.add_sub_cancel,move_ge hj']
  change Emb A.turn B.turn F ∧ F A.turn.n = B.turn.n ∧ F A.turn.root = B.turn.root
  refine ⟨⟨by rw [ho _ hn,a.zero],Nat.le_of_eq hn',?_,?_⟩,hn',?_⟩
  · intro i j hij hj
    rw [turn_n] at hj
    by_cases hy : j < A.n
    · rw [ho _ (by omega),ho _ hy]; exact a.mono hij (by omega)
    rw [hnew j (by omega)]
    by_cases hx : i < A.n
    · rw [ho _ hx]
      have h1 := a.mono hx (Nat.le_refl _)
      have h2 := a.weak (by omega : A.root ≤ j-A.w) (by omega)
      omega
    rw [hnew _ (by omega)]
    exact Nat.add_lt_add_right (a.mono (by omega) (by omega)) _
  · intro i hi r hr
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i A.n with hx | hx | hx
    · have hy : f i < B.n := by rw [←he]; exact a.mono hx (Nat.le_refl _)
      rw [ho _ hx,turn_old hx,ho _ (Nat.lt_of_le_of_lt (A.le _ _) hx)]
      exact (a.hit (Nat.le_of_lt hx) _).turn_old hy
    · subst i
      apply Chain.step
      rw [hs,hb.turn_seam,hl.turn_seam,seam,seam,← ht]
      by_cases hy : r < A.top
      · rw [if_pos hy,if_pos hy,ho _ (A.lt hn _)]
        have c := a.next (Nat.le_refl _) r
        rw [he] at c
        exact c.turn_old (B.lt hb.npos _)
      rw [if_neg hy,if_neg hy,ho _ (Nat.lt_trans (A.lt hl.pos _) hl.lt)]
      have c := a.next (Nat.le_of_lt hl.lt) r
      rw [hu] at c
      exact c.turn_old (Nat.lt_trans (B.lt hb.pos _) hb.lt)
    · let j := i-A.w
      have hj : A.root < j := by unfold j; omega
      have hj' : j ≤ A.n := by unfold j; omega
      rw [show i = j+A.w by unfold j; omega,hl.turn_copy hj hj',
        ← move_ge (Nat.le_of_lt hj) A.w,shift _ hj',shift _ (Nat.le_trans (A.le _ _) hj')]
      apply (a.hit hj' _).map _
      intro i _ le
      exact moved a hl he ht hu hm (Nat.le_trans le (a.size hj')) _
  rw [hl.turn_root,hb.turn_root,hs]

theorem aligned (a : Emb A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (hm : A.Marked) (k : Nat) :
    ∃ g, Emb (A.expand k) (B.expand k) g := by
  have hb := a.live hl he
  have aux : ∃ g, Emb (A.pump k) (B.pump k) g ∧ g (A.pump k).n = (B.pump k).n ∧
      g (A.pump k).root = (B.pump k).root := by
    induction k with
    | zero => exact ⟨f,a,he,hu⟩
    | succ k ih =>
      obtain ⟨g,e,n,u⟩ := ih
      exact ⟨_,turn e (hl.pump k) n (by rw [hl.pump_top,hb.pump_top,ht]) u (hm.pump hl k)⟩
  obtain ⟨g,e,_⟩ := aux
  rw [hl.expand,hb.expand]
  exact ⟨_, e.drop (hl.pump k).npos⟩

theorem rank [Rank h] (a : Emb A B f) (hm : A.Marked) : A ≼ʳ B := by
  induction B using (Below.wellFounded h).induction generalizing A f with
  | h B ih =>
    rcases Nat.eq_or_lt_of_le a.bound with he|lt
    · by_cases hl : A.Live
      · have l := a.live hl he
        by_cases e : A.top = B.top ∧ f A.root = B.root
        · apply Weak.of_terms
          intro k _
          obtain ⟨g,b⟩ := aligned a hl he e.1 e.2 hm k
          have t := expand_below l.npos k
          exact (ih _ t b (hm.expand k)).thenBelow t
        exact (ih _ l.lower_below (a.lower hl he e) hm).trans l.lower_below.weak
      apply Weak.of_terms
      intro k hn
      have hp := a.pos hn (Nat.le_refl _)
      have t := (drop_step (by omega : 0 < B.n)).below
      rw [inert hl]
      exact (ih _ t (a.drop hn) (hm.take _)).thenBelow t
    have hd : (B.take (f A.n)).n = f A.n := Nat.min_eq_left (Nat.le_of_lt lt)
    have p := B.take_pre (f A.n)
    have db : B.take (f A.n) ≺ʳ B := p.desc.strict (fun e => by rw [e] at lt; omega)
    exact (ih _ db (a.cut p (by omega)) hm).trans db.weak

end BM.Table.Free.MarkedSource

#print axioms BM.Table.Free.MarkedSource.rank
