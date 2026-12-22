import SCGTrack
import SCGShelf

namespace SCG.F
variable {i j k : Idx} {p q n : ℕ} {a b c t u v x y z : F} {P Q : Path}
  {D : Idx → F → Prop}

/-- n copies of a sibling. -/
def tiles (i : Idx) (a : F) : ℕ → F
  | 0 => nil
  | n+1 => node i a (tiles i a n)

/-- n nested copies of the path from a p-node to the deleted slot. -/
def stack (p : ℕ) (P : Path) : ℕ → F
  | 0 => nil
  | n+1 => one ↑p (P.run (stack p P n))

/-- n consecutive ordinary roots with identical groups of markers. -/
def climb (p : ℕ) (a : F) : ℕ → F
  | 0 => nil
  | n+1 => one ↑p (a ++ climb (p+1) a n)

abbrev mark : F := one ⊤ nil

@[simp] theorem tiles_zero : tiles i a 0 = nil := rfl
theorem tiles_succ : tiles i a (n+1) = node i a (tiles i a n) := rfl
@[simp] theorem stack_zero : stack p P 0 = nil := rfl
theorem stack_succ : stack p P (n+1) = one ↑p (P.run (stack p P n)) := rfl
@[simp] theorem climb_zero : climb p a 0 = nil := rfl
theorem climb_succ : climb p a (n+1) = one ↑p (a ++ climb (p+1) a n) := rfl

theorem tiles_lt (i : Idx) (a : F) (n : ℕ) : tiles i a n < tiles i a (n+1) := by
  induction n with
  | zero => exact nil_lt_node
  | succ _ ih => exact node_lt_node_same.mpr ih

theorem stack_lt (p : ℕ) (P : Path) (n : ℕ) : stack p P n < stack p P (n+1) := by
  induction n with
  | zero => exact nil_lt_node
  | succ _ ih => exact one_lt_one.mpr (P.strictMono ih)

theorem climb_lt (p : ℕ) (a : F) (n : ℕ) : climb p a n < climb p a (n+1) := by
  induction n generalizing p with
  | zero => exact nil_lt_node
  | succ _ ih => exact one_lt_one.mpr (cat_lt_cat.mpr (ih _))

theorem stack_lt_leaf (p : ℕ) (P : Path) (n : ℕ) : stack p P n < leaf (p+1) := by
  cases n with
  | zero => exact nil_lt_node
  | succ m => exact lt_idx (coe_lt_succ _)

theorem climb_lt_marker (p : ℕ) (a : F) (n : ℕ) : climb p a n < mark := by
  cases n with
  | zero => exact nil_lt_node
  | succ m => exact lt_idx (WithTop.coe_lt_top _)

theorem tiles_all (w : D i a) (n : ℕ) : (tiles i a n).All D := by
  induction n with
  | zero => exact all_nil
  | succ n ih => exact ⟨w,ih⟩

theorem walk_tiles (w : Walk j (tiles i a n) k b) : Walk j (one i a) k b := by
  induction n with
  | zero => exact (not_walk_nil w).elim
  | succ n ih =>
    rcases walk_node.mp w with g|g
    · exact walk_node.mpr (.inl g)
    exact ih g

theorem tracks_tiles (l : a < b) (h : Tracks b a) (n : ℕ) :
    Tracks (one i b) (tiles i a n) := by
  cases n with
  | zero => exact Tracks.erase _
  | succ n =>
    refine ⟨(lt_arg l).le,?_⟩
    intro p c w
    have tr : Tracks (one i b) (one i a) := h.run (.enter i .hole)
    exact (tr.src (walk_tiles w)).extend (node_le_node_same.mpr nil_le)

theorem safe_tiles (h : Safe (one i a)) (n : ℕ) : Safe (tiles i a n) := by
  induction n with
  | zero => exact safe_nil
  | succ _ ih => exact ⟨h.1,h.args,ih⟩

theorem tracks_horizontal (i : Idx) (a : F) (n : ℕ) :
    Tracks (one i (a ++ leaf 0)) (tiles i a n) := by
  apply tracks_tiles (lt_cat.mpr (by simp [leaf,one]))
  simpa using (Tracks.erase (leaf 0)).run (.before a)

theorem safe_horizontal (h : Safe (one i (a ++ leaf 0))) (n : ℕ) :
    Safe (tiles i a n) := by
  have tr : Tracks (a ++ leaf 0) a := by simpa using (Tracks.erase (leaf 0)).run (.before a)
  exact safe_tiles ⟨fun _ e => tr.noBack (h.hd e),(safe_cat.mp h.args).1,safe_nil⟩ n

theorem tracks_vertical (p : ℕ) (P : Path) (n : ℕ) :
    Tracks (one ↑p (P.run (leaf (p+1)))) (stack p P n) := by
  induction n with
  | zero => exact Tracks.erase _
  | succ n ih =>
    have l := (stack_lt_leaf p P n).le
    refine ⟨one_le_one.mpr (P.mono l),?_⟩
    intro q b w
    rcases walk_node.mp w with ⟨g,⟨e,rfl⟩|v⟩|v
    · obtain rfl := WithTop.coe_eq_coe.mp e
      exact Source.first (P.mono l)
    · rcases Path.track_or l v with f|⟨_,r⟩
      · exact f.enter g
      exact (ih.src r).extend (stack_lt _ _ _).le
    exact (not_walk_nil v).elim

theorem stack_blocked (g : (↑(p+1) : Idx) ≤ ↑q) (w : Walk ↑q (stack p P n) ↑q b) :
    False := by
  cases n with
  | zero => exact not_walk_nil w
  | succ n =>
    rcases walk_node.mp w with ⟨l,_⟩|l
    · exact (coe_lt_succ p).not_ge (g.trans l)
    exact not_walk_nil l

theorem stack_under (s : Safe (stack p P n)) (w : Walk ↑p (stack p P n) ↑p b) :
    b < P.run (stack p P n) := by
  cases n with
  | zero => exact (not_walk_nil w).elim
  | succ n =>
    have l := P.strictMono (stack_lt p P n)
    rcases walk_node.mp w with ⟨_,⟨_,rfl⟩|v⟩|v
    · exact l
    · exact (s.hd rfl v).trans l
    exact (not_walk_nil v).elim

theorem safe_vertical (li : P.live ↑(p+1)) (h : Safe (one ↑p (P.run (leaf (p+1))))) (n : ℕ) :
    Safe (stack p P n) := by
  induction n with
  | zero => exact safe_nil
  | succ n ih =>
    have l := (stack_lt_leaf p P n).le
    apply safe_one (Path.safe_if_blocked li l (fun _ g _ w => stack_blocked g w) ih h.args)
    intro b w
    rcases Path.track_or l w with f|⟨_,r⟩
    · exact f.noBack (h.hd rfl)
    exact stack_under ih r

theorem walk_climb (w : Walk ↑q (climb p a n) ↑q b) (g : q < p) : Walk ↑q a ↑q b := by
  induction n generalizing p with
  | zero => exact (not_walk_nil w).elim
  | succ n ih =>
    rcases walk_node.mp w with ⟨_,⟨e,_⟩|r⟩|r
    · exact (g.ne (WithTop.coe_eq_coe.mp e)).elim
    · exact (walk_cat.mp r).elim id (fun h => ih h (by omega))
    exact (not_walk_nil r).elim

theorem tracks_climb (p : ℕ) (a : F) (n : ℕ) :
    Tracks (one ↑p (a ++ mark)) (climb p a n) := by
  cases n with
  | zero => exact Tracks.erase _
  | succ n =>
    have l : a ++ climb (p+1) a n < a ++ mark := cat_lt_cat.mpr (climb_lt_marker _ _ _)
    refine ⟨one_le_one.mpr l.le,?_⟩
    intro q b w
    rcases walk_node.mp w with ⟨g,⟨e,rfl⟩|r⟩|r
    · obtain rfl := WithTop.coe_eq_coe.mp e
      exact Source.first l.le
    · have u : Walk ↑q a ↑q b := (walk_cat.mp r).elim id
        (fun h => walk_climb h (Nat.lt_succ_of_le (WithTop.coe_le_coe.mp g)))
      have h : Source (a ++ mark) (a ++ climb (p+1) a n) q b := by
        have v : Source ((Path.before a).run mark) ((Path.before a).run (climb (p+1) a n)) q b :=
          Source.fixed (by rw [Path.run_before]; exact walk_cat.mpr (.inl u))
            (by simpa only [Path.run_before,cat_nil] using u.hit.count_lt)
        simpa only [Path.run_before] using v
      exact h.enter g
    exact (not_walk_nil r).elim

theorem safe_climb (s : Safe a) (p n : ℕ) (h : ∀ q, p ≤ q → NoBack q a) :
    Safe (climb p a n) := by
  induction n generalizing p with
  | zero => exact safe_nil
  | succ n ih =>
    apply safe_one (safe_cat.mpr ⟨s,ih _ (fun q g => h q (by omega))⟩)
    intro b w
    have u : Walk ↑p a ↑p b :=
      (walk_cat.mp w).elim id (fun h => walk_climb h (Nat.lt_succ_self p))
    exact (h p le_rfl u).trans_le le_cat

end SCG.F
