import SCGShelf

namespace SCG.F
variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F}
  {P Q : Idx → F → Prop}

def maxRoot : F → ℕ
  | nil => 3
  | node i _ t => max (i.untopD 0) t.maxRoot

theorem maxRoot_ge (a : F) : 3 ≤ a.maxRoot := by
  induction a with
  | nil => exact le_rfl
  | node i b t _ ih => exact ih.trans (le_max_right _ _)

theorem maxRoot_pivot (p : ℕ) (a : F) : (pivot p a).maxRoot ≤ a.maxRoot := by
  induction a with
  | nil => exact le_rfl
  | node i b t _ ih =>
    rcases lt_or_ge i (cut p) with l|l
    · rw [pivot,high_of_lt l]
      exact maxRoot_ge _
    rw [pivot,high_of_le l,maxRoot,maxRoot]
    exact max_le_max le_rfl ih

theorem pivot_eq_head (l : a.maxRoot ≤ p+1) : pivot p a = a.hdTop := by
  induction a with
  | nil => rfl
  | node i b t _ ih =>
    have e := max_le_iff.mp l
    cases i using WithTop.recTopCoe with
    | top =>
      rw [pivot,hdTop,high_of_le le_top,high_of_le le_rfl]
      exact congrArg (node ⊤ b) (ih e.2)
    | coe q =>
      have m : (↑q : Idx) < cut p := idx_lt_succ_iff.mpr (WithTop.coe_le_coe.mpr e.1)
      rw [pivot,hdTop,high_of_lt m,high_of_lt (WithTop.coe_lt_top q)]

abbrev Below (i : Idx) (x : F) (j : Idx) (y : F) : Prop :=
  Prod.Lex (· < ·) (· < ·) (y.count,y.maxRoot - j.untopD 0)
    (x.count,x.maxRoot - i.untopD 0)

theorem below_count (h : y.count < x.count) : Below i x j y := .left _ _ h

theorem below_next (h : crown (p+1) ≤ a.hdTop) (c : a.hdTop ≤ S) : Below ↑p a ↑(p+1) a := by
  have l : p+1 ≤ 3 := by
    exact le_of_not_gt (fun m => (crown_strict m).not_ge (h.trans c))
  apply Prod.Lex.right
  simp only [WithTop.untopD_coe]
  have := maxRoot_ge a
  omega

theorem below_pivot (h : a.hdTop < pivot p a) : Below ↑p a ↑(p+1) (pivot p a) := by
  have m : p+1 < a.maxRoot := lt_of_not_ge fun l => h.ne (pivot_eq_head l).symm
  have l : (pivot p a).count ≤ a.count := high_count _ _
  rw [Below,Prod.lex_def]
  simp only [WithTop.untopD_coe]
  have := maxRoot_pivot p a
  omega

theorem below_whole (i : Idx) (x : F) : x.All (Below i x) :=
  all_visible fun _ _ w => below_count w.hit.count_lt

theorem crown_count (h : crown p ≤ a) : 2 ≤ a.count := by
  cases a with
  | nil => simp [crown,one] at h
  | node j b t =>
    obtain rfl := top_le_iff.mp (idx_le h)
    have hb := arg_le h
    cases b with
    | nil => simp [leaf,one] at hb
    | node => simp only [count_node]; omega

theorem Ready.below (h : Ready i a) : (F.layer i a).All (Below i a) := by
  cases i using WithTop.recTopCoe with
  | top => exact below_whole _ _
  | coe p =>
    rw [layer_coe,stair,all_cat]
    have m := below_whole (↑p) a
    rcases lt_or_ge a.hdTop (crown (p+1)) with l|l
    · rw [front_of_lt l,body_of_lt l]
      refine ⟨m.high _,?_⟩
      rcases regular_cases p a with e|⟨s,_,e⟩
      · rw [e]
        exact m.low _
      rw [e]
      exact ⟨below_pivot s,m.low _⟩
    rw [front_of_le l,body_of_le l]
    refine ⟨all_one.mpr (below_count ?_),all_one.mpr (below_next l h.cap)⟩
    have q := (crown_count l).trans (head_count a)
    simp only [leaf,count_one,count_nil]
    omega

def onArgs (f : Idx → F → F) : F → F
  | nil => nil
  | node i a t => node i (f i a) (onArgs f t)

theorem onArgs_congr {f g : Idx → F → F} (h : x.All (fun i a => f i a = g i a)) :
    onArgs f x = onArgs g x := by
  induction x with
  | nil => rfl
  | node i a t _ ih => rw [onArgs,onArgs,h.1,ih h.2]

def writeArg (i : Idx) (a : F) : F :=
  onArgs (fun j b => if _h : Below i a j b then writeArg j b else nil) (layer i a)
termination_by (a.count,a.maxRoot - i.untopD 0)
decreasing_by exact _h

def encode := onArgs writeArg

theorem writeArg_eq (h : Ready i a) : writeArg i a = encode (layer i a) := by
  rw [writeArg]
  exact onArgs_congr (g := writeArg) (h.below.imp (fun _ _ v => dif_pos v))

@[simp] theorem encode_nil : encode nil = nil := rfl
@[simp] theorem encode_node : encode (node i a t) = node i (writeArg i a) (encode t) := rfl
@[simp] theorem encode_cat : encode (x ++ y) = encode x ++ encode y := by induction x <;> simp_all

@[simp] theorem encode_high (i : Idx) : encode (high i x) = high i (encode x) := by
  induction x with
  | nil => rfl
  | node j a t _ ih =>
    rcases lt_or_ge j i with l|l
    · rw [high_of_lt l, encode_node, high_of_lt l, encode_nil]
    · rw [high_of_le l, encode_node, encode_node, high_of_le l, ih]

@[simp] theorem encode_low (i : Idx) : encode (low i x) = low i (encode x) := by
  induction x with
  | nil => rfl
  | node j a t _ ih =>
    rcases lt_or_ge j i with l|l
    · rw [low_of_lt l, encode_node, low_of_lt l]
    · rw [low_of_le l, encode_node, low_of_le l, ih]

theorem all_encode : All P (encode x) ↔ All (fun i a => P i (writeArg i a)) x := by
  induction x <;> simp_all

@[simp] theorem lo_encode : Lo i (encode x) ↔ Lo i x := all_encode
@[simp] theorem hi_encode : Hi i (encode x) ↔ Hi i x := all_encode
@[simp] theorem atMost_encode : AtMost i (encode x) ↔ AtMost i x := all_encode

@[simp] theorem writeArg_nil (p : ℕ) : writeArg ↑p nil = nil := by
  rw [writeArg_eq (ready_nil p)]
  change encode (front p nil ++ body p nil) = nil
  have l : nil.hdTop < crown (p+1) := nil_lt_node
  rw [front_of_lt l,body_of_lt l,regular,if_neg (show ¬ nil.hdTop < pivot p nil from lt_irrefl nil)]
  rfl

@[simp] theorem encode_leaf (p : ℕ) : encode (leaf p) = leaf p := by simp [leaf,one]

@[simp] theorem encode_crown (p : ℕ) : encode (crown p) = crown p := by
  change encode (node ⊤ (leaf p) nil) = node ⊤ (leaf p) nil
  rw [encode_node,writeArg_eq (ready_top_leaf p),layer_top,encode_leaf,encode_nil]

theorem writeArg_head (h : Ready ↑p a) : (writeArg ↑p a).hdTop = encode (front p a) := by
  rw [writeArg_eq h,layer_coe,← stair_head h.ot p, hdTop, encode_high]

theorem writeArg_kids (h : Ready ↑p a) : (writeArg ↑p a).kids = encode (body p a) := by
  rw [writeArg_eq h,layer_coe,← stair_kids h.ot p, kids, encode_low]

theorem encode_strict_on (h : x.All P) (g : y.All Q)
    (f : ∀ ⦃j b c⦄, P j b → Q j c → b < c → writeArg j b < writeArg j c)
    (l : x < y) : encode x < encode y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | node i a t _ ih =>
    cases y with
    | nil => exact (not_lt_nil l).elim
    | node j b u =>
      rw [encode_node,encode_node]
      rcases node_lt_iff.mp l with r|⟨rfl,r|⟨rfl,r⟩⟩
      · exact lt_idx r
      · exact lt_arg (f h.1 g.1 r)
      · exact node_lt_node_same.mpr (ih h.2 g.2 r)

theorem writeArg_strict {i : Idx} {a b : F} (x : Ready i a) (y : Ready i b) (l : a < b) :
    writeArg i a < writeArg i b := by
  rw [writeArg_eq x,writeArg_eq y]
  apply encode_strict_on (all_and.mpr ⟨x.below,x.layer.all⟩) y.layer.all _ (layer_strict x.ot x.clear l)
  intro j c d w g h
  exact writeArg_strict w.2 g h
termination_by (a.count,a.maxRoot - i.untopD 0)
decreasing_by exact w.1

theorem encode_strict (nx : Shelf x) (ny : Shelf y) (h : x < y) :
    encode x < encode y := encode_strict_on nx.all ny.all (fun _ _ _ => writeArg_strict) h

theorem encode_mono (nx : Shelf x) (ny : Shelf y) (h : x ≤ y) : encode x ≤ encode y := by
  rcases h.lt_or_eq with l|rfl
  · exact (encode_strict nx ny l).le
  exact le_rfl

#print axioms encode_strict

end SCG.F
