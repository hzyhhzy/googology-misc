import HardyRegular

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F
variable {i : Idx} {a t x y : F} {k p n : ℕ}

/-- A bound on all *finite* indices, including those inside a marked node. -/
def Indices (k : ℕ) : F → Prop
  | nil => True
  | node i a t => i.untopD 0 ≤ k ∧ Indices k a ∧ Indices k t

namespace Indices

theorem mono (h : Indices k x) (u : k ≤ n) : Indices n x := by
  induction x with
  | nil => trivial
  | node _ _ _ ih it => exact ⟨h.1.trans u,ih h.2.1,it h.2.2⟩

theorem cat : Indices k (x ++ y) ↔ Indices k x ∧ Indices k y := by
  induction x with
  | nil => simp [Indices]
  | node i a t _ ih => rw [node_cat,Indices,Indices,ih]; tauto

theorem high (h : Indices k x) (i : Idx) : Indices k (F.high i x) :=
  (cat.mp (by rwa [high_low] : Indices k (F.high i x ++ F.low i x))).1

theorem low (h : Indices k x) (i : Idx) : Indices k (F.low i x) :=
  (cat.mp (by rwa [high_low] : Indices k (F.high i x ++ F.low i x))).2

theorem crown (h : p ≤ k) : Indices k (F.crown p) :=
  ⟨Nat.zero_le _,⟨h,trivial,trivial⟩,trivial⟩

theorem bound (h : Indices k x) (l : 3 ≤ k) : x.maxRoot ≤ k := by
  induction x with
  | nil => exact l
  | node i a t _ ih => exact max_le h.1 (ih h.2.2)

theorem all (h : Indices k x) : x.All (fun _ a => Indices k a) := by
  induction x with
  | nil => trivial
  | node i a t _ ih => exact ⟨h.2.1,ih h.2.2⟩

theorem indices_layer (h : Indices k a) (l : 3 ≤ k) (r : Ready i a) : Indices k (layer i a) := by
  cases i using WithTop.recTopCoe with
  | top => exact h
  | coe p =>
    rw [layer_coe,stair,cat]
    rcases lt_or_ge a.hdTop (F.crown (p+1)) with g|g
    · rw [front_of_lt g,body_of_lt g]
      refine ⟨h.high _,?_⟩
      rcases regular_cases p a with e|⟨s,_,e⟩
      · rw [e];exact h.low _
      have b : p+1 < a.maxRoot := lt_of_not_ge fun q => s.ne (pivot_eq_head q).symm
      rw [e]
      exact ⟨b.le.trans (h.bound l),h.high _,h.low _⟩
    have b : p+1 ≤ 3 := le_of_not_gt fun v => (crown_strict v).not_ge (g.trans r.cap)
    rw [front_of_le g,body_of_le g]
    exact ⟨crown (b.trans l),b.trans l,h,trivial⟩

theorem encode_of (h : Indices k x) (u : x.All fun j b => Indices k (writeArg j b)) :
    Indices k (encode x) := by
  induction x with
  | nil => trivial
  | node i a t _ it => exact ⟨h.1,u.1,it h.2.2 u.2⟩

theorem indices_arg {a : F} {i : Idx} (h : Indices k a) (l : 3 ≤ k) (r : Ready i a) :
    Indices k (writeArg i a) := by
  rw [writeArg_eq r]
  have q := h.indices_layer l r
  apply encode_of q
  apply (all_and.mpr ⟨r.below,all_and.mpr ⟨q.all,r.layer.all⟩⟩).imp
  intro j b w
  exact indices_arg w.2.1 l w.2.2
termination_by (a.count,a.maxRoot - i.untopD 0)
decreasing_by exact w.1

theorem written (h : Indices k x) (l : 3 ≤ k) (r : Shelf x) : Indices k (encode x) :=
  h.encode_of ((all_and.mpr ⟨h.all,r.all⟩).imp fun _ _ v => v.1.indices_arg l v.2)

end Indices

def Cap (k p : ℕ) (y : F) :=
  ∀ ⦃x⦄, Indices k x → Physical x → AtMost ↑p x → x < y

theorem Cap.lower {a b : F} (h : Cap k (p+1) b)
    (hi : Hi ⊤ a) (lim : ∀ ⦃z⦄, F.Box p z → z.hdTop ≤ a) :
    Cap k p (one ↑p (a ++ b)) := by
  intro x r e v
  cases x with
  | nil => exact nil_lt_node
  | node i c t =>
    rcases v.1.lt_or_eq with u|u
    · exact lt_idx u
    subst i
    apply lt_arg
    rcases (lim e.box).lt_or_eq with d|d
    · have h1 : a ≤ high ⊤ (a ++ b) := by rw [hi.high_cat];exact le_cat
      exact lt_of_high_lt (i := ⊤) (d.trans_le h1)
    have l := h (r.2.1.low ⊤) (e.args.low ⊤) e.box.child
    have w := (cat_lt_cat (x := c.hdTop)).mpr l
    change c.hdTop ++ c.kids < _ at w
    rwa [show c.hdTop ++ c.kids = c from high_low _ _, d] at w

theorem cap_climb (v : k < p+n) : Cap k p (climb p S (n+1)) := by
  induction n generalizing p with
  | zero =>
    intro x h _ w
    cases x with
    | nil => exact nil_lt_node
    | node i a t =>
      rcases w.1.lt_or_eq with g|g
      · exact lt_idx g
      subst i
      exact (v.not_ge h.1).elim
  | succ n ih =>
    rw [climb_succ]
    exact (ih (p := p+1) (by omega)).lower (hi_crown _) (fun _ e => e.cap)

theorem before_first (r : Rooted x) (e : Indices k x) : x < first k := by
  rw [first,outside_run]
  have c := cap_climb (k := k) (p := 3) (n := k) (by omega)
  have s : Cap k 2 (frame 2 (climb 3 S (k+1))) := c.lower (hi_crown 3) (fun _ h => h.limit)
  have t := s.lower (a := F.crown 2) (p := 1) (hi_crown _) (fun _ h => h.limit)
  exact (t.lower (a := F.crown 1) (p := 0) (hi_crown _) (fun _ h => h.limit)) e r.1 r.2

#print axioms Indices.written
#print axioms before_first

end
end SCG.Hardy
