import ParenLeg
/-!
Locate the first direct edge to [u,i). At that cell
the ordinary search must have come through i.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def escapeRow (P : Table h) (u i x : Nat) :=
  first (fun r => decide (u≤P.p x r ∧ P.p x r<i)) h

def escapeCol (P : Table h) (u i d j : Nat) :=
  first (fun x => decide (d≤x ∧ P.escapeRow u i x≠0)) (j-1)

def ClosedTo (P : Table h) (u i d e : Nat) :=
  ∀ ⦃x r⦄, d≤x → x<e → 0<r → u≤P.p x r → i≤P.p x r

theorem escapeRow_ne (lo : 0<u) (hr : 0<r) (a : u≤P.p x r) (b : P.p x r<i) :
    P.escapeRow u i x≠0 := by
  intro e
  have rh : r≤h := by
    apply Nat.le_of_not_gt;intro g;rw [P.above g] at a;omega
  exact BM.first.none e hr rh (decide_eq_true ⟨a,b⟩)

structure Escape (P : Table h) (m t u i j d e s : Nat) : Prop extends Leg P m t u i j d where
  de : d≤e
  ej : e<j
  earlier : ClosedTo P u i d e
  rowPos : 0<s
  sh : s≤h
  out : u≤P.p e s
  small : P.p e s<i
  lower : ∀ ⦃r⦄, 0<r → r<s → u≤P.p e r → i≤P.p e r

theorem Leg.noEscape (w : Leg P m t u i j d) (eq : P.escapeCol u i d j=0) :
    ClosedTo P u i d j := by
  intro x r dx xj hr ge
  apply Nat.le_of_not_gt;intro lt
  have e := escapeRow_ne w.up hr ge lt
  exact BM.first.none eq (by have := w.arm.gt;omega : 0<x) (by omega) (decide_eq_true ⟨dx,e⟩)

theorem Leg.escape (w : Leg P m t u i j d) (ne : P.escapeCol u i d j≠0) :
    Escape P m t u i j d (P.escapeCol u i d j) (P.escapeRow u i (P.escapeCol u i d j)) := by
  let e := P.escapeCol u i d j
  have a : d≤e ∧ P.escapeRow u i e≠0 := of_decide_eq_true (BM.first.hit ne)
  have b : e≤j-1 := BM.first.le _ _
  have c : u≤P.p e (P.escapeRow u i e) ∧ P.p e (P.escapeRow u i e)<i :=
    of_decide_eq_true (BM.first.hit a.2)
  change Escape _ _ _ _ _ _ _ e _
  refine ⟨w,a.1,by have := w.arm.gt;omega,?_,Nat.pos_of_ne_zero a.2,
    BM.first.le _ _,c.1,c.2,?_⟩
  · intro x r dx xj hr ge
    apply Nat.le_of_not_gt;intro lt
    have f := escapeRow_ne w.up hr ge lt
    exact BM.first.earlier (by have := w.arm.gt;omega : 0<x) xj (decide_eq_true ⟨dx,f⟩)
  intro r hr rs ge
  apply Nat.le_of_not_gt;intro lt
  exact BM.first.earlier hr rs (decide_eq_true ⟨ge,lt⟩)

namespace Escape

theorem ui' (w : Escape P m t u i j d e s) : u<i := Nat.lt_of_le_of_lt w.out w.small
theorem ep (w : Escape P m t u i j d e s) : 0<e :=
  Nat.lt_of_lt_of_le (Nat.lt_trans w.ip w.arm.gt) w.de
theorem en (w : Escape P m t u i j d e s) : e≤P.n :=
  Nat.le_trans (Nat.le_of_lt w.ej) w.jn

theorem tall (w : Escape P m t u i j d e s) : 1<s := by
  have := w.rowPos
  apply Nat.lt_of_not_ge;intro le
  have f := w.small
  rw [show s=1 by omega] at f
  rcases Nat.eq_or_lt_of_le w.de with eq|gt
  · rw [←eq,w.arm.edge] at f;omega
  have := w.tree gt w.en
  have := w.arm.gt
  omega

theorem prev (w : Escape P m t u i j d e s) : i≤P.p e (s-1) :=
  w.lower (by have := w.tall;omega) (by have := w.tall;omega)
    (Nat.le_trans w.out (w.mp.row_le w.en (Nat.sub_le _ _)))

theorem through (w : Escape P m t u i j d e s) :
    Chain P s (P.p e (s-1)) i ∧ Chain P s i (P.p e s) := by
  have c := w.ord.nearby w.en w.rowPos
  obtain ⟨x,hx,xi,lt,l⟩ := Chain.crossed c w.small w.prev
  have ge := Nat.le_trans w.out l.le
  have h := Nat.lt_of_le_of_lt hx.le (P.lt w.ep _)
  have eq : x=i := by
    by_cases dx : d≤x
    · exact False.elim ((Nat.not_le_of_lt lt) (w.earlier dx h w.rowPos ge))
    have h' := w.mp.mono (Nat.le_trans (P.le _ _) w.en) hx (Nat.sub_le s 1)
    have f := w.mp.mono w.en (Chain.step h') (by have := w.tall;omega : 1≤s-1)
    by_cases eq : x=i
    · exact eq
    have z : Branch P i e d := ⟨w.arm.gt,w.arm.edge,w.stem w.de w.en⟩
    exact False.elim (dx (z.low f (by omega)))
  rw [eq] at hx l
  exact ⟨hx,.step l⟩

theorem low (w : Escape P m t u i j d e s) : s<m := by
  have e := (w.through.2.next (Nat.ne_of_gt w.small)).le
  apply Nat.lt_of_not_ge;intro ge
  have l := w.mp.row_le w.src.2.1.le ge
  have := w.src.2.2
  have := w.out
  omega

end Escape
end BM.Table
