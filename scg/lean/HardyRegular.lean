import HardyMachine

namespace SCG.Hardy
open scoped Classical
noncomputable section

/-! Norm regularity for the actual BM4 expansion. These are the
quantitative forms of the arguments in SCGCofinal. -/
open F
variable {i j : Idx} {n p : ℕ} {P Q : F.Path} {x y a b t : F} {f : ℕ → F}

def Regular (x : F) (f : ℕ → F) : Prop :=
  ∀ ⦃y n⦄, Physical y → y < x → y.count ≤ n → y < f n

theorem Regular.run (u : Regular x f) (P : F.Path) :
    Regular (P.run x) (fun n => P.run (f n)) := by
  induction P with
  | hole => exact u
  | skip i a P ih =>
    intro y n ny l e
    cases y with
    | nil => exact nil_lt_node
    | node j b t =>
      rw [count_node] at e
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨rfl,g⟩⟩
      · exact lt_idx g
      · exact lt_arg g
      exact node_lt_node_same.mpr (ih ny.rest g (by omega))
  | enter i P ih =>
    intro y n ny l e
    cases y with
    | nil => exact nil_lt_node
    | node j b t =>
      rw [count_node] at e
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨_,g⟩⟩
      · exact lt_idx g
      · exact lt_arg (ih ny.args g (by omega))
      exact (not_lt_nil g).elim

theorem tile_above (u : Under (one i a) x) (e : x.count < n) : x < tiles i a n := by
  induction x generalizing n with
  | nil =>
    cases n
    · exact (Nat.not_lt_zero _ e).elim
    exact nil_lt_node
  | node j b t _ ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ e).elim
    | succ n =>
      rw [count_node] at e
      rcases (idx_le u.1).lt_or_eq with l|l
      · exact lt_idx l
      subst j
      rcases (one_le_one.mp u.1).lt_or_eq with l|l
      · exact lt_arg l
      subst b
      exact node_lt_node_same.mpr (ih u.2 (by omega))

theorem horizontal_regular (i : Idx) (a : F) :
    Regular (one i (a ++ leaf 0)) (fun n => tiles i a (n+1)) := by
  intro x n nx l e
  refine tile_above ?_ (Nat.lt_succ_of_le e)
  cases x with
  | nil => exact all_nil
  | node j b t =>
    have m : one j b ≤ one i a := by
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨_,g⟩⟩
      · exact (lt_idx g).le
      · exact one_le_one.mpr (lt_cat_leaf0 g)
      exact (not_lt_nil g).elim
    exact ⟨m,nx.under.mono m⟩

theorem stack_fits (li : P.live ↑(p+1)) (s : Safe x) (g : NoBack p x)
    (l : x < P.run (leaf (p+1))) (e : x.count < n) : x < P.run (stack p P n) := by
  induction n generalizing x with
  | zero => exact (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    rcases lt_or_ge x (P.run nil) with h|h
    · exact h.trans_le (P.mono nil_le)
    obtain ⟨z,_,u,_,_,f,r⟩ := F.Path.inside h l
    cases z with
    | nil => exact f _ nil_lt_node
    | node j a t =>
      have v : j < ↑(p+1) := by
        rcases node_lt_iff.mp u with m|⟨_,m⟩
        · exact m
        simp at m
      rcases (idx_lt_succ_iff.mp v).lt_or_eq with m|m
      · exact f _ (lt_idx m)
      subst j
      have w : Walk ↑p x ↑p a := r (F.Path.live_mono li (coe_le_succ _)) (.root le_rfl)
      have b := w.hit.count_lt
      exact f _ (lt_arg (ih (w.safe s) (w.noBack s) ((g w).trans l) (by omega)))

theorem vertical_regular (li : P.live ↑(p+1)) :
    Regular (one ↑p (P.run (leaf (p+1)))) (fun n => stack p P (n+1)) := by
  intro x n nx l e
  cases x with
  | nil => exact nil_lt_node
  | node i a t =>
    rw [count_node] at e
    rcases node_lt_iff.mp l with m|⟨rfl,m|⟨_,m⟩⟩
    · exact lt_idx m
    · exact lt_arg (stack_fits li (Physical.safe nx.args) nx.box.smaller m (by omega))
    exact (not_lt_nil m).elim

theorem climb_fits (hi : Hi ⊤ a) (nx : Physical x) (s : Box p x)
    (g : a < crown (p+1)) (u : x.hdTop ≤ a) (e : x.count < n) :
    x < a ++ climb (p+1) a n := by
  induction n generalizing p x with
  | zero => exact (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    rcases u.lt_or_eq with l|l
    · exact (lt_of_high_lt (i := ⊤) (l.trans_eq hi.high_eq.symm)).trans_le le_cat
    have d : a ++ x.kids = x := by rw [← l,hdTop,kids,high_low]
    refine d.symm.trans_lt (cat_lt_cat.mpr ?_)
    have nk : Physical x.kids := nx.low ⊤
    have m := s.child
    have w := s.lift (l.trans_lt g)
    generalize b : x.kids = t at nk m w ⊢
    cases t with
    | nil => exact nil_lt_node
    | node i c t =>
      rcases m.1.lt_or_eq with r|r
      · exact lt_idx r
      subst i
      have z : c.hdTop ≤ a := (w.1 rfl).trans_eq l
      have g' := g.trans (crown_strict (Nat.lt_succ_self _))
      have := kids_cons_count b
      exact lt_arg (ih nk.args nk.box g' z (by omega))

theorem mark_regular (hi : Hi ⊤ a) (g : a < crown (p+1)) :
    Regular (one ↑p (a ++ mark)) (fun n => climb p a (n+1)) := by
  intro x n nx l e
  cases x with
  | nil => exact nil_lt_node
  | node i b t =>
    rw [count_node] at e
    rcases node_lt_iff.mp l with m|⟨rfl,m|⟨_,m⟩⟩
    · exact lt_idx m
    · exact lt_arg (climb_fits hi nx.args nx.box g (head_le_of_lt_mark m) (by omega))
    exact (not_lt_nil m).elim

theorem sweep_regular (s : Sweep x f) (e : Physical x) : Regular x f := by
  cases s with
  | horizontal P i a => exact (horizontal_regular i a).run P
  | vertical P p Q h => exact (vertical_regular h).run P
  | marked P p a h =>
    exact (mark_regular h (box_before_mark h (P.norm_sub e)).2.1).run P

theorem crest_regular : Regular crest first :=
  (mark_regular (p := 3) (hi_crown 3) (crown_strict (by decide))).run outside

theorem regular_first (e : Rooted x) (h : x.count ≤ n) : x < first n :=
  crest_regular e.1 e.lt_crest h

#print axioms sweep_regular
#print axioms regular_first

end
end SCG.Hardy
