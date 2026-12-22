import SCGBlocks

namespace SCG.F
variable {i j k : Idx} {p q n : ℕ} {a b c t u v x y z : F} {P Q : Path}
  {D : Idx → F → Prop}

theorem Norm.under_mono (h : Norm D y) (l : y ≤ x) (hx : Under v x) : Under v y := by
  cases x with
  | nil => rw [le_nil_iff.mp l]; exact all_nil
  | node j b t => exact (h.under_of_le l).mono hx.1

theorem Norm.atMost_mono (h : Norm D y) (l : y ≤ x) (hx : AtMost i x) : AtMost i y := by
  cases x with
  | nil => rw [le_nil_iff.mp l]; exact all_nil
  | node j b t => exact (h.under_of_le l).atMost.mono hx.1

theorem Norm.lo_mono (h : Norm D y) (l : y ≤ x) (hx : Lo i x) : Lo i y := by
  cases x with
  | nil => rw [le_nil_iff.mp l]; exact all_nil
  | node j b t => exact (h.under_of_le l).atMost.lo hx.1

theorem Norm.cross (h : Norm D (x ++ y)) : x.All (fun i a => Under (one i a) y) := by
  induction x with
  | nil => exact all_nil
  | node j b t _ ih =>
    rw [node_cat] at h
    exact ⟨(all_cat.mp h.under).2,ih h.rest⟩

theorem Norm.shorten (h : Norm D (t ++ x)) (n : Norm D y) (l : y ≤ x) : Norm D (t ++ y) :=
  Norm.cat (norm_cat h).1 n (h.cross.imp fun _ _ w => n.under_mono l w)

theorem Path.norm_sub (P : Path) (h : Norm D (P.run x)) : Norm D x := by
  induction P with
  | hole => exact h
  | skip i a P ih => exact ih h.rest
  | enter i P ih => exact ih h.args

theorem high_cat_of_lo (h : Lo i y) : high i (x ++ y) = high i x := by
  induction x with
  | nil => exact h.high_eq
  | node j b t _ ih =>
    rcases lt_or_ge j i with g|g
    · rw [node_cat,high_of_lt g,high_of_lt g]
    rw [node_cat,high_of_le g,high_of_le g,ih]

theorem hi_of_last (n : Norm D (t ++ one ⊤ a)) : Hi ⊤ t :=
  n.cross.imp fun _ _ w => idx_le (all_one.mp w)

def Allows (p : ℕ) (h : F) (j : Idx) (b : F) :=
  j = ⊤ ∨ j ≤ ↑(p+1) ∧ (h < crown (p+1) → j = ↑(p+1) → b.hdTop ≤ h)

theorem Box.all (h : Box p a) : a.All (Allows p a.hdTop) := by
  have s : (a.hdTop ++ a.kids).All (Allows p a.hdTop) := by
    refine all_cat.mpr ⟨(hi_high ⊤ a).imp fun _ _ w => Or.inl (top_le_iff.mp w),?_⟩
    by_cases l : a.hdTop < crown (p+1)
    · exact (all_and.mpr ⟨h.child,h.lift l⟩).imp fun _ _ w => Or.inr ⟨w.1,fun _ => w.2⟩
    exact h.child.imp fun _ _ w => Or.inr ⟨w,fun r => (l r).elim⟩
  simpa only [hdTop,kids,high_low] using s

theorem box_of_all (nx : Physical x) (h : x.All (Allows p x.hdTop))
    (c : x.hdTop ≤ S) (l : x.hdTop ≤ crown (p+1)) (b : NoBack p x) : Box p x := by
  have m := (all_and.mpr ⟨nx.lo_low ⊤,h.low ⊤⟩).imp fun _ _ w => w.2.resolve_left w.1.ne
  exact ⟨c,l,m.imp fun _ _ w => w.1,fun v => m.imp fun _ _ w => w.2 v,b⟩

theorem Allows.down (h : Allows p x i a) (e : i ≠ ⊤) (l : one j b ≤ one i a) :
    Allows p x j b := by
  obtain ⟨u,v⟩ := h.resolve_left e
  have m := idx_le l
  refine Or.inr ⟨m.trans u,?_⟩
  rintro g rfl
  obtain rfl := le_antisymm u m
  exact (high_mono ⊤ (one_le_one.mp l)).trans (v g rfl)

def LocalOK (x y : F) :=
  ∀ ⦃t⦄, Physical (t ++ x) → Physical (t ++ y) →
    ∀ ⦃i⦄, Shape i (t ++ x) → (∀ p : ℕ, i = ↑p → NoBack p (t ++ y)) → Shape i (t ++ y)

theorem LocalOK.back (l : LocalOK x y) (nx : Physical x) (ny : Physical y)
    (s : Shape i x) (b : ∀ p : ℕ, i = ↑p → NoBack p y) : Shape i y :=
  l (t := nil) nx ny s b

theorem LocalOK.skip (h : LocalOK x y) : LocalOK (node i a x) (node i a y) := by
  intro t nx ny j s b
  have r (z) : t ++ node i a z = (t ++ one i a) ++ z := by rw [cat_assoc,one_cat]
  rw [r] at nx ny s b ⊢
  exact h nx ny s b

theorem local_last (l : y ≤ one i a) (hi : i = ⊤ → Hi ⊤ y) : LocalOK (one i a) y := by
  intro t nx ny j s b
  have k : t ++ y ≤ t ++ one i a := cat_le_cat.mpr l
  induction j using WithTop.recTopCoe with
  | top => exact ny.lo_mono k s
  | coe p =>
    change Box p _ at s
    have u := high_mono ⊤ k
    refine box_of_all ny ?_ (u.trans s.cap) (u.trans s.limit) (b p rfl)
    by_cases e : i = ⊤
    · subst i
      have h := all_cat.mpr ⟨hi_of_last nx,hi rfl⟩
      exact h.imp fun _ _ g => Or.inl (top_le_iff.mp g)
    have d : Lo ⊤ (one i a) := all_one.mpr (lt_top_iff_ne_top.mpr e)
    have n := (norm_cat ny).2
    have g : (t ++ y).hdTop = (t ++ one i a).hdTop :=
      (high_cat_of_lo (n.lo_mono l d)).trans (high_cat_of_lo d).symm
    rw [g]
    have z := all_cat.mp s.all
    exact all_cat.mpr ⟨z.1,(n.under_of_le l).imp fun _ _ h => (all_one.mp z.2).down e h⟩

theorem physical_cut_last (h : Physical (t ++ one i a)) (s : Shape j (t ++ one i a)) :
    Shape j t := by
  have l := local_last (i := i) (a := a) nil_le (fun _ => all_nil)
  rw [← cat_nil (x := t)]
  refine l h (by rw [cat_nil]; exact (norm_cat h).1) s ?_
  rintro p rfl
  have v := (Tracks.erase (one i a)).run (Path.before t)
  rw [Path.run_before,Path.run_before] at v
  exact v.noBack (shape_coe.mp s).smaller

theorem Path.replace_aux (P : Path) (l : y ≤ x) (v : LocalOK x y) (nx : Physical (P.run x))
    (ny : Physical y) (sy : Safe (P.run y)) :
    Physical (P.run y) ∧ LocalOK (P.run x) (P.run y) := by
  induction P with
  | hole => exact ⟨ny,v⟩
  | skip i a P ih =>
    obtain ⟨n,h⟩ := ih nx.rest sy.tail
    exact ⟨⟨nx.hd,nx.args,n.under_mono (P.mono l) nx.under,n⟩,h.skip⟩
  | enter i P ih =>
    obtain ⟨n,h⟩ := ih nx.args sy.args
    have g := h.back nx.args n nx.hd sy.1
    exact ⟨norm_one.mpr ⟨g,n⟩,
      local_last (one_le_one.mpr (P.mono l)) (fun e => all_one.mpr e.ge)⟩

theorem Path.replace (P : Path) (l : y ≤ one i a) (hi : i = ⊤ → Hi ⊤ y)
    (nx : Physical (P.run (one i a))) (ny : Physical y) (sy : Safe (P.run y)) :
    Physical (P.run y) :=
  (P.replace_aux l (local_last l hi) nx ny sy).1

theorem Path.restore (P : Path) (t : Tracks (one i a) y) (hi : i = ⊤ → Hi ⊤ y)
    (nx : Rooted (P.run (one i a))) (ny : Physical y) : Rooted (P.run y) := by
  have n := P.replace t.le hi nx.1 ny (t.preserves ny.safe nx.1.safe)
  exact ⟨n,n.atMost_mono (P.mono t.le) nx.2⟩

#print axioms Path.restore

end SCG.F
