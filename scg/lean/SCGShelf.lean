import SCGStair
import SCGDecodeOT

namespace SCG.F
variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F} {P : Idx → F → Prop}

theorem zero_idx_le (i : Idx) : (↑(0 : ℕ) : Idx) ≤ i := by
  cases i using WithTop.recTopCoe with
  | top => exact le_top
  | coe q => exact WithTop.coe_le_coe.mpr (Nat.zero_le _)

theorem coe_le_succ (p : ℕ) : (↑p : Idx) ≤ ↑(p+1) :=
  WithTop.coe_le_coe.mpr (Nat.le_succ _)
theorem coe_lt_succ (p : ℕ) : (↑p : Idx) < ↑(p+1) :=
  WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)

structure Ready (i : Idx) (a : F) : Prop where
  ot : OT a
  clear : Clear i a
  lt : a < R
  sub : ∀ ⦃b⦄, Hit ↑(0 : ℕ) a b → b < R
  marker : i = ⊤ → Lo ⊤ a

structure Shelf (x : F) : Prop where
  ot : OT x
  all : x.All Ready

theorem Ready.cap (h : Ready i a) : a.hdTop ≤ S := head_le_of_lt_R h.lt

theorem Ready.norm (h : Ready i a) : OT (one i a) :=
  norm_one.mpr ⟨h.clear,h.ot⟩

theorem Ready.next (h : Ready ↑p a) : Ready ↑(p+1) a :=
  ⟨h.ot,h.clear.mono (coe_le_succ _),h.lt,h.sub,fun e => (WithTop.coe_ne_top e).elim⟩

theorem Ready.pivot (h : Ready ↑p a) : Ready ↑(p+1) (F.pivot p a) :=
  ⟨h.ot.high _,h.next.clear.high _,(high_le _ _).trans_lt h.lt,fun _ w => h.sub w.full,
    fun e => (WithTop.coe_ne_top e).elim⟩

theorem ready_nil (p : ℕ) : Ready ↑p nil :=
  ⟨norm_nil,clear_nil,nil_lt_node,fun _ g => (not_hit_nil g).elim,
   fun _ => all_nil⟩

theorem ready_top_leaf (p : ℕ) : Ready ⊤ (leaf p) := by
  have lo : Lo ⊤ (leaf p) := all_one.mpr (WithTop.coe_lt_top _)
  refine ⟨ot_leaf p, lo.clear,lt_idx (WithTop.coe_lt_top p),?_,fun _ => lo⟩
  intro a h
  rcases hit_node.mp h with ⟨_,rfl|g⟩|g
  · exact nil_lt_node
  · exact (not_hit_nil g).elim
  exact (not_hit_nil g).elim

theorem Shelf.crown (p : ℕ) : Shelf (F.crown p) :=
  ⟨ot_crown p,all_one.mpr (ready_top_leaf p)⟩

theorem Ready.single (h : Ready i a) : Shelf (one i a) :=
  ⟨h.norm,all_one.mpr h⟩

theorem All.split (h : x.All P) (i : Idx) : (high i x).All P ∧ (low i x).All P :=
  all_cat.mp (by rwa [high_low] : (high i x ++ low i x).All P)

theorem All.high (h : x.All P) (i : Idx) : (F.high i x).All P := (h.split i).1
theorem All.low (h : x.All P) (i : Idx) : (F.low i x).All P := (h.split i).2

theorem Shelf.high (h : Shelf x) (i : Idx) : Shelf (F.high i x) :=
  ⟨h.ot.high _, h.all.high i⟩

theorem Shelf.low (h : Shelf x) (i : Idx) : Shelf (F.low i x) :=
  ⟨h.ot.low _, h.all.low i⟩

theorem Shelf.cat_cut (hx : Shelf x) (hy : Shelf y) (hi : Hi i x) (lo : Lo i y) :
    Shelf (x ++ y) :=
  ⟨hx.ot.cat_cut hy.ot hi lo, all_cat.mpr ⟨hx.all,hy.all⟩⟩

theorem All.walk (f : ∀ ⦃i a⦄, Walk i x i a → P i a) : x.All P := by
  induction x with
  | nil => exact all_nil
  | node j b t _ ih => exact ⟨f (.root le_rfl),ih fun _ _ w => f (.next w)⟩

theorem all_root (f : ∀ ⦃i a⦄, Hit ↑(0 : ℕ) x a → Clear i a → OT a → P i a)
    (ot : OT x) : x.All P := by
  induction x with
  | nil => exact all_nil
  | node j b t _ ih =>
    exact ⟨f (.root (zero_idx_le j)) ot.hd ot.args,
      ih (fun _ _ h => f (.next h)) ot.rest⟩

theorem all_visible (f : ∀ ⦃i a⦄, Walk ↑(0 : ℕ) x i a → P i a) : x.All P := by
  induction x with
  | nil => exact all_nil
  | node j b t _ ih => exact ⟨f (.root (zero_idx_le _)),ih fun _ _ w => f (.next w)⟩

theorem Ready.shelf (r : Ready i a) : Shelf a := by
  refine ⟨r.ot, ?_⟩
  have mk : a.All (fun j b => j = ⊤ → Lo ⊤ b) := by
    have u := hi_top_all (hi_high ⊤ a) (r.ot.high ⊤) r.cap
    rw [← high_low ⊤ a,all_cat]
    refine ⟨u.imp ?_,(r.ot.lo_low ⊤).imp ?_⟩
    · exact fun _ _ w _ => no_top_under_leaf w.2.2 w.2.1
    · exact fun _ _ l e => (l.ne e).elim
  have v : a.All (fun j b => OT b ∧ Clear j b ∧ b < R ∧
      ∀ ⦃c⦄, Hit ↑(0 : ℕ) b c → c < R) := by
    apply all_visible
    intro j b w
    refine ⟨w.hit.norm r.ot,w.data r.ot,r.sub w.hit,?_⟩
    intro c g
    obtain ⟨k,t⟩ := g.walk
    exact r.sub (w.trans t).hit
  exact (all_and.mpr ⟨v,mk⟩).imp fun _ _ h =>
    ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩

theorem Ready.regular (h : Ready ↑p a) : Shelf (F.regular p a) := by
  have n := h.shelf.low (cut p)
  rcases regular_cases p a with e|⟨_,l,e⟩
  · rw [e]
    exact n
  rw [e]
  exact ⟨⟨h.pivot.clear,h.pivot.ot,n.ot.under_of_le l,n.ot⟩,⟨h.pivot,n.all⟩⟩

theorem Ready.front (h : Ready ↑p a) : Shelf (F.front p a) := by
  rcases lt_or_ge a.hdTop (crown (p+1)) with l|l
  · rw [front_of_lt l]
    exact h.shelf.high ⊤
  rw [front_of_le l]
  exact Shelf.crown _

theorem Ready.body (h : Ready ↑p a) : Shelf (F.body p a) := by
  rcases lt_or_ge a.hdTop (crown (p+1)) with l|l
  · rw [body_of_lt l]
    exact h.regular
  rw [body_of_le l]
  exact h.next.single

theorem Ready.layer (h : Ready i a) : Shelf (F.layer i a) := by
  cases i using WithTop.recTopCoe with
  | top => exact h.shelf
  | coe p => exact h.front.cat_cut h.body (front_hi _ _) (body_lo h.ot _)

theorem segment_shelf (n : OT x) (l : x < E) : Shelf x ∧ AtMost ↑(0 : ℕ) x := by
  cases x with
  | nil => exact ⟨⟨norm_nil,all_nil⟩,all_nil⟩
  | node i a t =>
    obtain rfl := idx_zero (idx_le l.le)
    refine ⟨⟨n,?_⟩,n.atMost⟩
    have ar : a < R := by
      rcases node_lt_node.mp l with g|⟨_,g⟩
      · exact g
      exact (not_lt_nil g).elim
    have u := n.under_of_le (le_refl (node ↑(0 : ℕ) a t))
    apply (all_and.mpr ⟨n.all,u⟩).imp
    rintro j b ⟨⟨cl,ot⟩,e⟩
    obtain rfl := idx_zero (idx_le e)
    have l' := (one_le_one.mp e).trans_lt ar
    exact ⟨ot,cl,l',fun _ g => (cl g).trans l',fun eq => (WithTop.coe_ne_top eq).elim⟩

end SCG.F
