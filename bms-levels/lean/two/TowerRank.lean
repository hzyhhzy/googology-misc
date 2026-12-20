import TowerSlot
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

variable {w : List Nat}

theorem embed_pre (pr : Pre P Q) : Emb P Q id := by
  refine ⟨rfl,pr.le,fun h _ => h,?_⟩
  intro i hi r _
  rw [pr.eq hi]
  exact .one _ _ _

theorem padding (ha : a ≤ D.n) (p : Tree P) (q : Tree Q) (pr : Pre P Q)
    (lt : P.n<Q.n) (w : List Nat) :
    Pad (trail (glue (glue D leaf a) Q (D.n+1)) w) (glue D P a) (D.n+1) 1 (D.n+1) := by
  let E := glue D leaf a
  let X := glue E P (D.n+1)
  let Y := glue E Q (D.n+1)
  have e : E.n=D.n+1 := rfl
  have xn : X.n=E.n+P.n := rfl
  have yn : Y.n=E.n+Q.n := rfl
  have prex : Pre X Y := pre E (by omega) pr
  have lp := trail_pre Y w
  have twig : Twig X (D.n+1) :=
    ⟨by have := p.pos;omega,end_path E p (D.n+1)⟩
  refine ⟨X,X,_,prex.trans lp,.refl _,twig,twig,rfl,?_,image ha p⟩
  intro _
  have size : X.n+1 ≤ Y.n := by omega
  have c : Chain Y 1 (E.n+(P.n+1)) (E.n+1) :=
    shifted E (D.n+1) (q.path (Nat.succ_pos P.n) lt) lt Nat.one_pos
  rw [←Nat.add_assoc,←xn] at c
  exact ⟨Nat.lt_of_lt_of_le (by omega : X.n<Y.n) lp.le,c.pre lp size⟩

variable [R : Rank 2]

/-- Rank agreement inside any tree of already-open low attachments. -/
def Same (P Q : Table 2) : Prop :=
  ∀ ⦃D a w⦄, Valid D a w → trail (glue D P a) w ≈ʳ trail (glue D Q a) w

theorem Same.refl (P : Table 2) : Same P P := fun _ _ _ _ => .refl _

theorem Same.trans (f : Same P Q) (g : Same Q X) : Same P X :=
  fun _ _ _ e => (f e).trans (g e)

theorem Same.value (f : Same P Q) : P ≈ʳ Q := by
  have h : Valid nilT 0 [] := ⟨diag_ordinary _ _,.refl _,trivial⟩
  have w := f h
  rw [trail,trail,nil_glue,nil_glue] at w
  exact w

theorem same_graft (p : Tree P) (c : Chain P 1 P.n b) (l : 0<b) (f : Same Q X) :
    Same (glue P Q b) (glue P X b) := by
  intro D a w e
  rw [assoc D e.2.1.le c.le l,assoc D e.2.1.le c.le l]
  exact f (e.after p c l)

theorem same_end (p : Tree P) (q : Tree Q) (f : Same P Q) :
    Same (glue P leaf 1) (glue Q leaf 1) := by
  intro D a w e
  rw [assoc D e.2.1.le p.pos Nat.one_pos,assoc D e.2.1.le q.pos Nat.one_pos]
  exact f e.close

theorem copy (p : Tree P) (q : Tree Q) (pr : Pre P Q) (lt : P.n<Q.n) :
    Same (glue leaf Q 1) (glue P Q 1) := by
  intro D a w e
  have le := e.2.1.le
  have h := p.pos
  have left := e.here (tree leaf_tree q leaf_tree.last Nat.one_pos)
  have right := e.here (tree p q p.last Nat.one_pos)
  rw [assoc D le leaf_tree.pos Nat.one_pos] at left ⊢
  rw [assoc D le h Nat.one_pos] at right ⊢
  have slot := trail_slot (common (Q := Q) le p) e.2.2 (by simp) (by simp)
  have ep := (before (glue D leaf a) Q (D.n+1)).trans (trail_pre _ w)
  have eq := (before (glue D P a) Q (D.n+1)).trans (trail_pre _ w)
  refine ⟨?_,(padding le p q pr lt w).low slot eq left right.marked⟩
  have emb := embed_pre (slot_pre D le p.pos)
  have first : (trail (glue (glue D leaf a) Q (D.n+1)) w).take (D.n+1)=glue D leaf a :=
    ep.take_eq
  have second := eq.take_eq
  rw [glue_n] at second
  exact (slot.emb (f := id) (by rw [first,second];exact emb)
    (fun _ _ => rfl)).rank right.marked

end BM.Table.Tower
