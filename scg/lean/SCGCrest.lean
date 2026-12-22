import SCGCofinal

namespace SCG.F
variable {i j : Idx} {p q n : ℕ} {a b t x y : F}

def frame (p : ℕ) (a : F) : F := one ↑p (crown (p+1) ++ a)
def wrap (p : ℕ) (P : Path) := Path.enter ↑p ((Path.before (crown (p+1))).thenAt P)
def outside := wrap 0 (wrap 1 (wrap 2 .hole))
def crest := outside.run (one ↑(3 : ℕ) R)
def first (n : ℕ) := outside.run (climb 3 S (n+1))

theorem wrap_run (p : ℕ) (P : Path) (x : F) :
    (wrap p P).run x = frame p (P.run x) := by
  simp [wrap,frame]

theorem outside_run (x : F) : outside.run x = frame 0 (frame 1 (frame 2 x)) := by
  simp only [outside,wrap_run,Path.run_hole]

def CapAt (p : ℕ) (a : F) : Prop :=
  ∀ ⦃x⦄, Physical x → AtMost ↑p x → x < one ↑p a

theorem cap_three : CapAt 3 R := by
  intro x n u
  cases x with
  | nil => exact nil_lt_node
  | node i b t =>
    rcases u.1.lt_or_eq with l|l
    · exact lt_idx l
    subst i
    exact lt_arg (lt_R_of_head_le n.box.cap)

theorem CapAt.lower (h : CapAt (p+1) a) :
    CapAt p (crown (p+1) ++ one ↑(p+1) a) := by
  intro x n u
  cases x with
  | nil => exact nil_lt_node
  | node i b t =>
    rcases u.1.lt_or_eq with l|l
    · exact lt_idx l
    subst i
    apply lt_arg
    rcases n.box.limit.lt_or_eq with d|d
    · apply lt_of_high_lt (i := ⊤)
      exact d.trans_le (by
        rw [(hi_crown _).high_cat]
        exact le_cat)
    have l := h (n.args.low ⊤) n.box.child
    have w := (cat_lt_cat (x := b.hdTop)).mpr l
    change b.hdTop ++ b.kids < _ at w
    rwa [show b.hdTop ++ b.kids = b from high_low _ _, d] at w

theorem Rooted.lt_crest (h : Rooted x) : x < crest := by
  rw [crest,outside_run]
  exact cap_three.lower.lower.lower h.1 h.2

structure Tier (p : ℕ) (x : F) : Prop where
  phys : Physical x
  roots : AtMost ↑p x
  floor : ∀ ⦃q : ℕ⦄, q < p → ∀ ⦃b⦄, Walk ↑q x ↑q b → False

theorem below_crown (l : q < p) (w : Walk ↑q (crown p) ↑q b) : False := by
  rcases walk_node.mp w with ⟨_,⟨e,_⟩|w⟩|w
  · exact WithTop.coe_ne_top e
  · rcases walk_node.mp w with ⟨_,⟨e,_⟩|w⟩|w
    · exact l.ne (WithTop.coe_eq_coe.mp e)
    · exact not_walk_nil w
    exact not_walk_nil w
  exact not_walk_nil w

theorem Tier.frame (h : Tier (p+1) x) (l : p+1 ≤ 3) : Tier p (F.frame p x) := by
  constructor
  · have lo := h.roots.lo (WithTop.coe_lt_top _)
    have g := eq_or_cat_lt (hi_crown (p+1)) lo
    have c : crown (p+1) ≤ S := by
      rcases l.lt_or_eq with r|r
      · exact (crown_strict r).le
      rw [r]
    refine norm_one.mpr ⟨shape_coe.mpr ?_,(physical_crown _).cat_cut h.phys (hi_crown _) lo⟩
    refine ⟨g.1.le.trans c,g.1.le,?_,fun w => (w.ne g.1).elim,?_⟩
    · rw [kids,g.2]
      exact h.roots
    intro b w
    exact ((walk_cat.mp w).elim (below_crown (Nat.lt_succ_self _)) (fun w => h.floor (Nat.lt_succ_self _) w)).elim
  · exact all_one.mpr le_rfl
  intro q r b w
  have u := r.trans (Nat.lt_succ_self p)
  rcases walk_node.mp w with ⟨_,⟨e,_⟩|w⟩|w
  · exact r.ne (WithTop.coe_eq_coe.mp e)
  · exact (walk_cat.mp w).elim (below_crown u) (fun w => h.floor u w)
  exact not_walk_nil w

theorem tier_climb (n : ℕ) : Tier 3 (climb 3 S n) := by
  have s := physical_crown 3
  have hi := hi_crown 3
  have m : S < crown (3+1) := crown_strict (by decide)
  exact ⟨physical_climb hi s le_rfl 3 n m.le (NoBack.higher hi s le_rfl le_rfl),
    climb_bound _ _ _,fun _ l _ w => below_crown l (walk_climb w l)⟩

theorem first_rooted (n : ℕ) : Rooted (first n) := by
  rw [first,outside_run]
  have h := (((tier_climb (n+1)).frame (by decide)).frame (by decide)).frame (by decide)
  exact ⟨h.phys,h.roots⟩

theorem approach_first : Approaches crest first :=
  (approach_climb (p := 3) (hi_crown 3) (crown_strict (by decide))).run outside

theorem above_any (h : Rooted x) : ∃ n, x < first n := approach_first h.1 h.lt_crest

#print axioms Rooted.lt_crest
#print axioms first_rooted
#print axioms above_any
end SCG.F
