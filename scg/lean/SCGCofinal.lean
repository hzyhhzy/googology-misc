import SCGPreserve

namespace SCG.F
variable {i j k : Idx} {p q n : ℕ} {a b c t u v x y z : F} {P Q : Path} {f : ℕ → F}

def Approaches (x : F) (f : ℕ → F) : Prop :=
  ∀ ⦃y⦄, Physical y → y < x → ∃ n : ℕ, y < f n

theorem Approaches.run (h : Approaches x f) (P : Path) :
    Approaches (P.run x) (fun n => P.run (f n)) := by
  induction P with
  | hole => exact h
  | skip i a P ih =>
    intro y ny l
    cases y with
    | nil => exact ⟨0,nil_lt_node⟩
    | node j b t =>
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨rfl,g⟩⟩
      · exact ⟨0,lt_idx g⟩
      · exact ⟨0,lt_arg g⟩
      obtain ⟨n,m⟩ := ih ny.rest g
      exact ⟨n,node_lt_node_same.mpr m⟩
  | enter i P ih =>
    intro y ny l
    cases y with
    | nil => exact ⟨0,nil_lt_node⟩
    | node j b t =>
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨_,g⟩⟩
      · exact ⟨0,lt_idx g⟩
      · obtain ⟨n,m⟩ := ih ny.args g
        exact ⟨n,lt_arg m⟩
      exact (not_lt_nil g).elim

theorem lt_cat_minimal (l : x < t ++ one i nil) (h : Hi i x) : x ≤ t := by
  induction t generalizing x with
  | nil =>
    cases x with
    | nil => exact le_rfl
    | node j b u =>
      have ji := le_antisymm (idx_le l.le) h.1
      subst j
      simp [one] at l
  | node j a t _ ih =>
    cases x with
    | nil => exact nil_le
    | node k b u =>
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨rfl,g⟩⟩
      · exact (lt_idx g).le
      · exact (lt_arg g).le
      exact node_le_node_same.mpr (ih g h.2)

theorem lt_cat_leaf0 (l : x < t ++ leaf 0) : x ≤ t :=
  lt_cat_minimal l (all_visible fun _ _ _ => zero_idx_le _)

theorem head_le_of_lt_mark (l : x < a ++ mark) : x.hdTop ≤ a :=
  lt_cat_minimal ((high_le _ x).trans_lt l) (hi_high _ _)

theorem tiles_above (h : Under (one i a) x) : ∃ n, x < tiles i a (n+1) := by
  induction x with
  | nil => exact ⟨0,nil_lt_node⟩
  | node j b t _ ih =>
    obtain ⟨n,g⟩ := ih h.2
    rcases (idx_le h.1).lt_or_eq with l|l
    · exact ⟨0,lt_idx l⟩
    subst j
    rcases (one_le_one.mp h.1).lt_or_eq with l|l
    · exact ⟨0,lt_arg l⟩
    subst b
    exact ⟨n+1,node_lt_node_same.mpr g⟩

theorem approach_horizontal (i : Idx) (a : F) :
    Approaches (one i (a ++ leaf 0)) (fun n => tiles i a (n+1)) := by
  intro x nx l
  apply tiles_above
  cases x with
  | nil => exact all_nil
  | node j b t =>
    have m : one j b ≤ one i a := by
      rcases node_lt_iff.mp l with g|⟨rfl,g|⟨_,g⟩⟩
      · exact (lt_idx g).le
      · exact one_le_one.mpr (lt_cat_leaf0 g)
      exact (not_lt_nil g).elim
    exact ⟨m,nx.under.mono m⟩

theorem Path.live_mono (h : P.live j) (l : i ≤ j) : P.live i := by
  induction P with
  | hole => trivial
  | skip _ _ _ ih => exact ih h
  | enter k _ ih => exact ⟨l.trans h.1, ih h.2⟩

theorem stack_above (li : P.live ↑(p+1)) {x : F} (s : Safe x) (g : NoBack p x)
    (l : x < P.run (leaf (p+1))) : ∃ n, x < P.run (stack p P n) := by
  rcases lt_or_ge x (P.run nil) with h|h
  · exact ⟨0,h⟩
  obtain ⟨z,_,u,_,k,f,r⟩ := Path.inside h l
  cases z with
  | nil => exact ⟨1,f _ nil_lt_node⟩
  | node j a t =>
    have v : j < ↑(p+1) := by
      rcases node_lt_iff.mp u with m|⟨_,m⟩
      · exact m
      simp at m
    rcases (idx_lt_succ_iff.mp v).lt_or_eq with m|m
    · exact ⟨1,f _ (lt_idx m)⟩
    subst j
    have w : Walk ↑p x ↑p a := r (Path.live_mono li (coe_le_succ _)) (.root le_rfl)
    obtain ⟨n,d⟩ := stack_above li (w.safe s) (w.noBack s) ((g w).trans l)
    exact ⟨n+1,f _ (lt_arg d)⟩
termination_by x.count
decreasing_by exact w.hit.count_lt

theorem approach_vertical (li : P.live ↑(p+1)) :
    Approaches (one ↑p (P.run (leaf (p+1)))) (fun n => stack p P (n+1)) := by
  intro x nx l
  cases x with
  | nil => exact ⟨0,nil_lt_node⟩
  | node i a t =>
    rcases node_lt_iff.mp l with m|⟨rfl,m|⟨_,m⟩⟩
    · exact ⟨0,lt_idx m⟩
    · obtain ⟨n,d⟩ := stack_above li (Physical.safe nx.args) nx.box.smaller m
      exact ⟨n,lt_arg d⟩
    exact (not_lt_nil m).elim

theorem climb_above (hi : Hi ⊤ a) {x : F} {p : ℕ} (nx : Physical x) (s : Box p x)
    (g : a < crown (p+1)) (u : x.hdTop ≤ a) :
    ∃ n, x < a ++ climb (p+1) a n := by
  rcases u.lt_or_eq with l|l
  · refine ⟨0,?_⟩
    rw [climb_zero,cat_nil]
    exact lt_of_high_lt (i := ⊤) (l.trans_eq hi.high_eq.symm)
  have d : a ++ x.kids = x := by rw [← l, hdTop,kids,high_low]
  suffices h : ∃ n, x.kids < climb (p+1) a n by
    obtain ⟨n,r⟩ := h
    exact ⟨n,d.symm.trans_lt (cat_lt_cat.mpr r)⟩
  have nk : Physical x.kids := nx.low ⊤
  have m := s.child
  have w := s.lift (l.trans_lt g)
  generalize e : x.kids = t at nk m w ⊢
  cases t with
  | nil => exact ⟨1,nil_lt_node⟩
  | node i b t =>
    rcases m.1.lt_or_eq with r|r
    · exact ⟨1,lt_idx r⟩
    subst i
    have z : b.hdTop ≤ a := (w.1 rfl).trans_eq l
    have g' := g.trans (crown_strict (Nat.lt_succ_self _))
    obtain ⟨n,h⟩ := climb_above hi nk.args nk.box g' z
    exact ⟨n+1,lt_arg h⟩
termination_by x.count
decreasing_by
  have := kids_cons_count e
  omega

theorem approach_climb (hi : Hi ⊤ a) (g : a < crown (p+1)) :
    Approaches (one ↑p (a ++ mark)) (fun n => climb p a (n+1)) := by
  intro x nx l
  cases x with
  | nil => exact ⟨0,nil_lt_node⟩
  | node i b t =>
    rcases node_lt_iff.mp l with m|⟨rfl,m|⟨_,m⟩⟩
    · exact ⟨0,lt_idx m⟩
    · obtain ⟨n,d⟩ := climb_above hi nx.args nx.box g (head_le_of_lt_mark m)
      exact ⟨n,lt_arg d⟩
    exact (not_lt_nil m).elim

#print axioms approach_horizontal
#print axioms approach_vertical
#print axioms approach_climb

end SCG.F
