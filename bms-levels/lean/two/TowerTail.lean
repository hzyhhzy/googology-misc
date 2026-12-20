import TowerGlue
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

variable {w : List Nat}

/-- Low leaves closing the surrounding copies, innermost first. -/
def trail : Table 2 → List Nat → Table 2
| D, [] => D
| D, x::xs => trail (glue D leaf x) xs

def Fits (D : Table 2) : Nat → List Nat → Prop
| _, [] => True
| i, x::xs => Chain D 1 i x ∧ Fits D x xs

theorem Fits.extend (f : Fits D i w) (pr : Pre D P) (b : i ≤ D.n)
    (c : Chain P 1 j i) : Fits P j w := by
  induction w generalizing i j with
  | nil => trivial
  | cons x xs ih =>
    rw [Fits] at f ⊢
    exact ⟨c.trans (f.1.pre pr b),ih f.2 (Nat.le_trans f.1.le b) (.refl _)⟩

theorem end_path (D : Table 2) (w : Tree P) (a : Nat) :
    Chain (glue D P a) 1 (glue D P a).n (D.n+1) :=
  shifted D a w.last (Nat.le_refl _) Nat.one_pos

theorem edge (ha : a ≤ D.n) (w : Tree P) :
    Chain (glue D P a) 1 (D.n+1) a := by
  apply Chain.step
  rw [start ha w.pos Nat.one_pos,if_pos rfl];exact .refl _

theorem trail_pre (D : Table 2) (w : List Nat) : Pre D (trail D w) := by
  induction w generalizing D with
  | nil => exact Pre.refl _
  | cons x xs ih => exact (before D leaf x).trans (ih _)

theorem trail_plain (f : Fits D D.n w) (o : D.Ordinary) : (trail D w).Ordinary := by
  induction w generalizing D with
  | nil => exact o
  | cons x xs ih =>
    rw [Fits] at f
    refine ih (D := glue D leaf x) ?_ (plain o leaf_tree f.1)
    exact f.2.extend (before _ _ _) f.1.le (edge f.1.le leaf_tree)

theorem trail_slot (slot : Slot P Q a 1 p q) (f : Fits D i w)
    (li : i ≤ D.n) (l : D.n ≤ a) : Slot (trail P w) (trail Q w) a 1 p q := by
  induction w generalizing P Q i with
  | nil => exact slot
  | cons x xs ih =>
    rw [Fits] at f
    have xl := f.1.le
    have sz := slot.size
    have ge := slot.ge
    have le := slot.le
    have hp := slot.left
    have hq := slot.right
    refine ih (P := glue P leaf x) (Q := glue Q leaf x) ?_ f.2 (by omega)
    refine ⟨hp,hq,by simp;omega,by simp;omega,by simp only [glue_n];omega,?_,?_⟩
    · intro u r hu
      have := hu.le
      rw [←(before P leaf x).eq (by omega : u ≤ P.n),
          ←(before Q leaf x).eq (by omega : u ≤ Q.n),slot.fixed hu]
    intro u hu hu' r hr
    by_cases prev : q+u ≤ Q.n
    · rw [←(before P leaf x).eq (by omega : p+u ≤ P.n),
          ←(before Q leaf x).eq prev]
      exact slot.tail hu prev r hr
    rw [glue_n,leaf_n] at hu'
    rw [show q+u=Q.n+1 by omega,show p+u=P.n+1 by omega,
      start (by omega : x≤P.n) leaf_tree.pos hr,start (by omega : x≤Q.n) leaf_tree.pos hr]
    apply Link.fixed
    split
    · rename_i e;exact .of_le (by omega) (by omega)
    exact .zero _ _ _

def Valid (D : Table 2) (a : Nat) (w : List Nat) : Prop :=
  D.Ordinary ∧ Chain D 1 D.n a ∧ Fits (glue D leaf a) (D.n+1) w

theorem Valid.here (e : Valid D a w) (p : Tree P) :
    (trail (glue D P a) w).Ordinary :=
  trail_plain (e.2.2.extend (slot_pre D e.2.1.le p.pos) (by simp) (end_path D p a))
    (plain e.1 p e.2.1)

theorem Valid.close (e : Valid D a w) : Valid D a ((D.n+1)::w) :=
  ⟨e.1,e.2.1,⟨.refl _,e.2.2⟩⟩

theorem Valid.after (e : Valid D a w) (p : Tree P) (hj : Chain P 1 P.n j)
    (pos : 0<j) : Valid (glue D P a) (D.n+j) w := by
  have h := e.2.1.le
  have pre := slot_pre D h p.pos
  have le := hj.le
  have atj := shifted D a hj (Nat.le_refl _) pos
  have path := shifted D a (p.path pos le) le Nat.one_pos
  refine ⟨plain e.1 p e.2.1,atj,e.2.2.extend (pre.trans (before _ _ _)) (by simp) ?_⟩
  exact (edge atj.le leaf_tree).trans (path.pre (before _ _ _) (by simp;omega))

end BM.Table.Tower
