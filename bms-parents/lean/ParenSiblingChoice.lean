import ParenCarry
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Trunk.insideTree (w : Trunk X n u m) (i : Nat) (h : n-1+1<i) (b : i≤X.n) :
    n-1<X.p i 1 := by have := w.lt;have := w.inner (by omega : n<i) b;omega

theorem Trunk.twig (w : Trunk X n u m) : Twig X (n-1) :=
  .of_chain (by have := w.start;have := w.lt;omega) w.insideTree

theorem Ballot.sibling [R : Rank h] (w : Ballot P X m t u) (c : Candidate P Y m t u) (lt : Y ≺ₗ X) :
    Sibling (Y.repin P.n t u) (X.repin P.n t u) (P.n-1) := by
  refine ⟨c.actual.trans w.actual.symm,w.trunk.mx,c.trunk.twig,w.trunk.twig,?_,
    c.trunk.insideTree,w.reaches c lt.asymm,(c.strict w lt).ne.symm⟩
  rw [Nat.sub_add_cancel (by have := w.length;omega : 1≤P.n),c.trunk.head,w.trunk.head]

variable [R : Rank h]
theorem Mutual.inserted (w : Mutual X Y a) (ma : A.Marked)
    (_le : a≤A.n) (same : A.take a=X.take a) :
    Mutual (A.insert X a) (A.insert Y a) A.n := by
  have x := insert_slot (Pre.by_take same.symm) w.out.ax
  have y := insert_slot (Pre.by_take (w.out.old.symm.trans same.symm)) w.out.ay
  have u := A.insert_pre X a
  have v := A.insert_pre Y a
  apply Mutual.build (x.marked w.out.mx (by rw [u.take_eq];exact ma))
    (y.marked w.out.my (by rw [v.take_eq];exact ma)) u.le v.le (u.take_eq.trans v.take_eq.symm)
  intro U V k f p q bg mu mv
  have l := x.back.comp p.toRebase
  have r := y.back.comp q.toRebase
  exact ⟨w.out.compare l r bg (fun _ _ => rfl) mu mv,
    w.back.compare r l bg.symm (fun _ _ => rfl) mv mu⟩

theorem Sibling.portable (w : Sibling X Y a) : Mutual (X.insert Y a) Y a := by
  have e := insert_slot (Pre.by_take w.old.symm) (Nat.le_of_lt w.y.pos)
  have p := X.insert_pre Y a
  have mx := w.mark.desc w.desc
  apply Mutual.build (e.marked w.mark (by rw [p.take_eq];exact mx)) w.mark
    (Nat.le_trans e.left e.le) e.ge e.common
  intro U V k f u v eq mu mv
  have lhs := u.frontAt e.left e.le
  rw [p.take_eq] at lhs
  apply w.rebased (e.chart u v eq) mu mv lhs.toRebase (q:=V.n) _
    (Nat.le_refl _) (g:=f) (fun _ _ => rfl)
  rw [V.take_all (Nat.le_refl _)];exact v.toRebase

omit R in
theorem Detached.sameInsert (w : Detached Y a h p) (same : A.take p=Y.take p)
    (le : p≤A.n) : Y.stitch A p=A.insert Y p := by
  have e := w.relax
  have s := insert_slot (Pre.by_take same.symm) w.le
  have b := e.slot (Nat.le_trans w.base le) (fun {_ _} h =>
    common_initial same (Nat.le_trans h.le w.base) _)
  exact b.uniqueness s.flip ((Y.stitch_pre A p).take_eq.trans (A.insert_pre Y p).take_eq.symm)

end BM.Table
