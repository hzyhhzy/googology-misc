import BMBranches
/-!
A positive-row action chooses an actual column or a witness on its
same-width lowering chain. If the shortening consumes a seam, leave
the old child tree active. Otherwise a finished tree may be dropped.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h}

structure Action (P X Z C G : Table h) (d : Nat) : Prop extends Pivot P X C G d where
  highRow : 1 < G.top
  via : Fall X Z
  lastZ : Fall Z C
  actual : C.n = G.root+d*G.w → Z = X

def Continues (P X G : Table h) := X.n < P.n ∧ P.childStart X G ≤ P.p (X.n+1) 1

instance : Decidable (P.Continues X G) := inferInstanceAs
  (Decidable (X.n < P.n ∧ P.childStart X G ≤ P.p (X.n+1) 1))

def Active (P X Z G : Table h) (d : Nat) :=
  Z ≠ X ∨ (G.root+d*G.w < X.n ∧ Z.Slips G.root (G.root+d*G.w) G.top) ∨ P.Continues X G

instance : Decidable (P.Active X Z G d) := inferInstanceAs
  (Decidable (Z ≠ X ∨ (G.root+d*G.w < X.n ∧ Z.Slips G.root (G.root+d*G.w) G.top) ∨
    P.Continues X G))

def retain (P X Z G : Table h) (d : Nat) :=
  if P.Active X Z G d then P.childStart X G-1 else X.n

def edited (P X Z G : Table h) (d : Nat) :=
  P.stitch (Z.quotient G d) (P.retain X Z G d)

def Capped (P : Table h) (a s p : Nat) :=
  ∀ ⦃i r⦄, p < i → i ≤ P.n → s < r → P.p i r ≠ a

def guarded (P : Table h) (a s p : Nat) :=
  (List.range h).any fun r => decide (s < r+1 ∧ p < P.lastRef a (r+1))

theorem unguarded (ha : 0 < a) : P.guarded a s p = false ↔ P.Capped a s p := by
  unfold guarded Capped
  rw [Bool.eq_false_iff]
  change (¬ ((List.range h).any fun r => decide (s < r+1 ∧ p < P.lastRef a (r+1))) = true) ↔ _
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro no i r hi _ hr e
    have h1 := (P.bound (by omega : 0 < r) (show P.p i r ≠ 0 by omega)).2.1
    have h2 := lastRef_hi ha (by omega) e
    apply no
    exact ⟨r-1,by omega,by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)];omega⟩
  rintro lim ⟨r,_,hr,hp⟩
  exact lim hp (P.lastRef_le _ _) hr (lastRef_hit (by omega))

theorem Region.detached (w : Region P a p) (mp : P.Marked)
    (cap : Capped P a s p) : Detached P a s p := by
  refine ⟨w.base,w.le,?_⟩
  intro i r hi hi' hr he
  rcases Nat.eq_or_lt_of_le (w.edge mp hi hi' hr he) with e|lt
  · exact .inr ⟨e,.inr (Nat.le_of_not_gt fun h => cap hi hi' h e)⟩
  exact .inl lt

theorem Slot.capped (w : Slot P Q a s p q) (ha : 0 < a) : P.Capped a s p := by
  intro i r hi hi' hr e
  have he := w.detached.safe hi hi' (by omega : 0 < r) (by rw [e];exact w.left)
  exact Nat.not_le_of_lt hr (he.limit (by omega) e)

namespace Action

theorem z (w : Action P X Z C G d) : Stage Z C G d :=
  ⟨w.toOrbit,w.via.plain w.input,w.lastZ⟩

theorem origin (w : Action P X Z C G d) (hi : i < X.n) (r : Nat) : Z.p i r = P.p i r :=
  (w.via.old hi r).trans (w.beginX.eq (Nat.le_of_lt hi) r)

theorem cut (w : Action P X Z C G d) : Branch P G.root X.n (P.childStart X G) :=
  w.branch w.highRow

theorem tree (w : Action P X Z C G d) : Branch Z G.root Z.n (P.childStart X G) :=
  w.marked_tree w.highRow w.z

theorem beforeTree (w : Action P X Z C G d) : Region P G.root (P.childStart X G-1) :=
  w.cut.before w.original w.beginX.le

theorem closed (w : Action P X Z C G d) (e : ¬ P.Active X Z G d) :
    Z = X ∧ P.retain X Z G d = X.n ∧ Region P G.root X.n := by
  refine ⟨by unfold Active at e;exact Classical.byContradiction fun f => e (.inl f),
    if_neg e,w.cut.after w.original w.beginX.le ?_⟩
  intro h
  exact Nat.lt_of_not_ge fun f => e (.inr (.inr ⟨h,f⟩))

theorem region (w : Action P X Z C G d) : Region P G.root (P.retain X Z G d) := by
  by_cases e : P.Active X Z G d
  · rw [retain,if_pos e];exact w.beforeTree
  rw [(w.closed e).2.1];exact (w.closed e).2.2

theorem kept (w : Action P X Z C G d) : P.retain X Z G d ≤ X.n := by
  unfold retain;split
  · have := w.cut.path.le;omega
  exact Nat.le_refl _

theorem fix (w : Action P X Z C G d) (ok : Safe G.root G.top r i) :
    (Z.quotient G d).p i r = P.p i r := by
  rw [w.z.common ok.le (by
    intro h;exact ok.limit (by rw [h];exact w.live.pos) h),w.origin (Nat.lt_of_le_of_lt ok.le w.anchor)]

theorem aligned (w : Action P X Z C G d) :
    Chain (Z.quotient G d) (G.top+1) G.root (P.p G.root (G.top+1)) := by
  rw [← w.origin w.anchor];exact w.z.bridge

theorem up (w : Action P X Z C G d) (q : Pre (Z.quotient G d) Q) : P ≺ₗ Q := by
  obtain ⟨r,z⟩ := w.z.raised
  have hi : (Z.quotient G d).n < X.n := by rw [←w.via.size];exact w.z.extent.2.2
  exact ((Diff.mk z.pos (Nat.le_trans (Nat.le_of_lt hi) w.beginX.le) z.right
    (fun j hj s => (w.origin (Nat.lt_trans hj hi) s).symm.trans (z.cols _ hj _))
    (fun s hs => (w.origin hi s).symm.trans (z.rows _ hs))
    (by rw [← w.origin hi];exact z.lt) : Diff P (Z.quotient G d) _ r).rightExt q).lex

end Action
end BM.Table
