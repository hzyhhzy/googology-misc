import ParenGatePatch
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def Carries (P Q : Table h) (i j r : Nat) :=
  ∀ ⦃s⦄, r≤s → P.p i s=Q.p j s

def TipTrace (P Q : Table h) (x a q p r : Nat) :=
  (Q.p q r=P.p x r ∧ (P.control x=r →
    Carries P Q x q r ∧ (Wall P a x → p=x))) ∨
  ∃ i, i<x ∧ Chain P 1 x i ∧ (a≤i ∨ P.p i r<P.p i 1) ∧ Carries P Q i q r

theorem GateSource.walk (w : GateSource P x Y C G d) (v : Fall Y V) (l : V.Live) :
    Chain P 1 x V.root := by
  have a := v.size
  have b := w.ny
  have h := v.first (by rw [b];exact w.pos)
  have k := (v.plain w.stage.input).marked.first (Nat.le_refl _) l
  rw [←l.root_eq] at k
  have z := h.trans ((k.next (Nat.ne_of_gt l.lt)).same (Q := Y) (fun _ _ n =>
    (v.old (Nat.lt_of_le_of_lt n (by rw [←a];exact V.lt (by have := l.lt;omega) _)) _).symm))
  rw [b] at z
  exact (show Chain Y 1 x V.root from .step z).same (fun _ _ n => (w.first n).symm)

namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem tip (hr : 0<r) (pos : 0<Q.p U.n r) (lt : Q.p U.n r<G.root)
    (head : U.n=G.root → G.top≤r) : TipTrace P Q x G.root U.n p r := by
  have s : ∀ ⦃j⦄, r≤j → Q.p U.n j=Z.p Z.n j := by
    intro j h
    rw [←w.place.eq (Nat.le_refl _)] at pos lt ⊢
    exact w.send hr pos lt head h
  by_cases a : Z=P.take x
  · have e : Carries P Q x U.n r := by
      intro j h
      exact (w.atTip a w.send hr pos lt head h).symm
    exact .inl ⟨(e (Nat.le_refl _)).symm,fun _ => ⟨e,fun g => w.close g a⟩⟩
  by_cases same : Z=Y
  · rw [same,w.ny] at s
    have g := w.input
    cases g with
    | plain _ _ => exact False.elim (a same)
    | @lower b m u t y _ c _ _ =>
      rcases Nat.lt_or_ge r m with l|l
      · have e := c.topX
        rw [control_take P y.le] at e
        exact .inl ⟨(s (Nat.le_refl _)).trans (y.lowerCrown.under l),fun h => False.elim (by omega)⟩
      have u0 := y.row
      have u1 := (y.ascend.next (Nat.ne_of_gt y.ub)).le
      have u2 := y.mp.row_le y.crown.le l
      have u3 := y.low
      exact .inr ⟨b,y.bx,y.firstPath,.inr (by omega),fun _ h =>
        ((s h).trans (y.lowerCrown.high (Nat.le_trans l h))).symm⟩
  have c := w.sourceZ.resolve_left a
  have z : Selected Y Z C G.root := by
    rw [c] at same ⊢
    unfold selectColumn at same ⊢
    split
    · rename_i e;rw [if_pos e] at same;exact False.elim (same rfl)
    exact external_correct w.stage.steps _
  have e := s (Nat.le_refl _)
  obtain ⟨V,v,u,h,av,k⟩ := z.source w.stage.ordinary.marked hr (by omega) (by omega) same
  have g : V.root<x := by rw [←w.ny,←v.size];exact u.lt
  refine .inr ⟨V.root,g,w.toGateSource.walk v u,.inl av,?_⟩
  intro j l
  rw [s l,←h,u.lower_high (by omega),v.old (by rw [w.ny];exact g),w.old g]

end GatePatch

end BM.Table
