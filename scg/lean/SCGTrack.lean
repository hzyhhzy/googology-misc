import SCGPath

/-! Propagation of the visible-descendant comparison under changes
at the rightmost position. -/
namespace SCG.F

variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F} {P Q : Path}

/-- Only the comparison with same-priority ordinary descendants. -/
def NoBack (p : ℕ) (x : F) := ∀ ⦃b⦄, Walk ↑p x ↑p b → b < x

def Safe : F → Prop
  | nil => True
  | node i a t => (∀ p : ℕ, i = ↑p → NoBack p a) ∧ Safe a ∧ Safe t

@[simp] theorem safe_nil : Safe nil := trivial
theorem Safe.hd (h : Safe (node i a t)) (e : i = ↑p) : NoBack p a := h.1 p e
theorem Safe.args (h : Safe (node i a t)) : Safe a := h.2.1
theorem Safe.tail (h : Safe (node i a t)) : Safe t := h.2.2
@[simp] theorem safe_cat : Safe (x ++ y) ↔ Safe x ∧ Safe y := by
  induction x with
  | nil => simp
  | node i a t _ ih =>
    rw [node_cat,Safe,Safe,ih]
    tauto

theorem safe_one (h : Safe a) (g : NoBack p a) : Safe (one ↑p a) := by
  refine ⟨?_,h,safe_nil⟩
  intro q e
  rwa [← WithTop.coe_eq_coe.mp e]

theorem Walk.safe (w : Walk i x j a) (s : Safe x) : Safe a := by
  induction w with
  | root => exact s.args
  | down _ _ ih => exact ih s.args
  | next _ ih => exact ih s.tail

theorem Walk.noBack (w : Walk i x ↑p a) (s : Safe x) : NoBack p a := by
  generalize e : (↑p : Idx) = j at w
  induction w with
  | root => exact s.hd e.symm
  | down _ _ ih => exact ih s.args e
  | next _ ih => exact ih s.tail e

theorem Physical.safe (h : Physical x) : Safe x := by
  induction x with
  | nil => exact safe_nil
  | node i a t ia it =>
    refine ⟨?_,ia h.args,it h.rest⟩
    intro p e
    subst i
    exact fun _ w => h.box.smaller w

theorem Path.safe_sub (P : Path) (h : Safe (P.run x)) : Safe x := by
  induction P with
  | hole => exact h
  | skip _ _ _ ih => exact ih h.tail
  | enter _ _ ih => exact ih h.args

def Source (x y : F) (p : ℕ) (b : F) :=
  ∃ c, Walk ↑p x ↑p c ∧ ∀ P : Path, c < P.run x → b < P.run y

structure Tracks (x y : F) : Prop where
  le : y ≤ x
  src : ∀ ⦃p : ℕ⦄ ⦃b⦄, Walk ↑p y ↑p b → Source x y p b

theorem Source.noBack (h : Source x y p b) (n : NoBack p x) : b < y := by
  obtain ⟨c,w,f⟩ := h
  exact f .hole (n w)

theorem Source.extend (h : Source x y p b) (l : y ≤ z) : Source x z p b := by
  obtain ⟨c,w,f⟩ := h
  exact ⟨c,w,fun P d => (f P d).trans_le (P.mono l)⟩

theorem Source.smaller (h : Source x y p b) (l : a ≤ b) : Source x y p a := by
  obtain ⟨c,w,f⟩ := h
  exact ⟨c,w,fun P d => l.trans_lt (f P d)⟩

theorem Source.fixed (w : Walk ↑p (P.run x) ↑p b) (l : b.count < (P.run nil).count) :
    Source (P.run x) (P.run y) p b := by
  refine ⟨b,w,?_⟩
  intro T h
  have k := l.trans_le (T.count_le _)
  have e : b < (T.thenAt P).run nil :=
    Path.stable_prefix (x := x) (by simpa using h) (by simpa only [Path.run_thenAt] using k)
  simpa only [Path.run_thenAt] using e.trans_le ((T.thenAt P).run_nil_le y)

theorem Source.first (l : y ≤ x) : Source (one ↑p x) (one ↑p y) p y := by
  refine ⟨x,.root le_rfl,?_⟩
  intro T h
  let C := T.thenAt (.enter ↑p .hole)
  have h' : x < C.run x := by simpa [C] using h
  simpa [C] using Path.overlap h' l

theorem Source.enter (h : Source x y p b) (l : (↑p : Idx) ≤ i) :
    Source (one i x) (one i y) p b := by
  obtain ⟨c,w,f⟩ := h
  refine ⟨c,.down l w,?_⟩
  intro T h
  let C := T.thenAt (.enter i .hole)
  simpa [C] using f C (by simpa [C] using h)

theorem Source.skip (h : Source x y p b) :
    Source (node i a x) (node i a y) p b := by
  obtain ⟨c,w,f⟩ := h
  refine ⟨c,.next w,?_⟩
  intro T h
  let C := T.thenAt (.skip i a .hole)
  simpa [C] using f C (by simpa [C] using h)

theorem Path.track_or (l : y ≤ x) (w : Walk ↑p (P.run y) ↑p b) :
    Source (P.run x) (P.run y) p b ∨ (P.live ↑p ∧ Walk ↑p y ↑p b) := by
  induction P with
  | hole => exact .inr ⟨trivial,w⟩
  | skip i a P ih =>
    rcases walk_node.mp w with ⟨g,⟨rfl,rfl⟩|v⟩|v
    · exact .inl (Source.fixed (.root g) (by rw [run_skip,count_node]; omega))
    · have k := v.hit.count_lt
      exact .inl (Source.fixed (.down g v) (by rw [run_skip,count_node]; omega))
    exact (ih v).imp_left Source.skip
  | enter i P ih =>
    rcases walk_node.mp w with ⟨g,⟨rfl,rfl⟩|v⟩|v
    · exact .inl (Source.first (P.mono l))
    · rcases ih v with r|⟨li,r⟩
      · exact .inl (r.enter g)
      exact .inr ⟨⟨g,li⟩,r⟩
    exact (not_walk_nil v).elim

theorem Tracks.refl (x : F) : Tracks x x := ⟨le_rfl,fun _ b w => ⟨b,w,fun _ l => l⟩⟩
theorem Tracks.erase (x : F) : Tracks x nil := ⟨nil_le,fun _ _ w => (not_walk_nil w).elim⟩

theorem Tracks.noBack (h : Tracks x y) (n : NoBack p x) : NoBack p y :=
  fun _ w => (h.src w).noBack n

theorem Tracks.run (t : Tracks x y) (P : Path) : Tracks (P.run x) (P.run y) := by
  refine ⟨P.mono t.le,?_⟩
  intro p b w
  rcases Path.track_or t.le w with h|⟨l,g⟩
  · exact h
  obtain ⟨c,r,f⟩ := t.src g
  refine ⟨c,Path.walk l r,?_⟩
  intro T h
  simpa only [Path.run_thenAt] using f (T.thenAt P) (by rwa [Path.run_thenAt])

theorem Tracks.preserves (t : Tracks x y) (sy : Safe y) (sx : Safe (P.run x)) :
    Safe (P.run y) := by
  induction P with
  | hole => exact sy
  | skip i a P ih => exact ⟨sx.1,sx.args,ih sx.tail⟩
  | enter i P ih =>
    exact ⟨fun p e => (t.run P).noBack (sx.hd e),ih sx.args,safe_nil⟩

theorem Path.safe_if_blocked (li : P.live i) (l : y ≤ x)
    (blocked : ∀ ⦃q : ℕ⦄, i ≤ ↑q → ∀ ⦃a⦄, Walk ↑q y ↑q a → False)
    (sy : Safe y) (sx : Safe (P.run x)) : Safe (P.run y) := by
  induction P with
  | hole => exact sy
  | skip j a P ih => exact ⟨sx.1,sx.args,ih li sx.tail⟩
  | enter j P ih =>
    refine ⟨?_,ih li.2 sx.args,safe_nil⟩
    intro q e b w
    rcases Path.track_or l w with h|⟨_,g⟩
    · exact h.noBack (sx.hd e)
    exact (blocked (li.1.trans_eq e) g).elim

end SCG.F
