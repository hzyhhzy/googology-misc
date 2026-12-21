import ParenGateHistory
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem along (hi : 0<i) (it : i≤t) (tx : t<x) (wall : Wall P i t)
    (h : Forbidden P i t l) (xl : x≤l) (jx : j<x) (c : Chain P 1 x j)
    (hr : 0<r) (lo : P.p i 1≤P.p j r) (small : P.p j r<i) :
    j=i ∧ P.p i r=P.p i 1 := by
  have pos := h.positive hi it (by omega)
  have n := w.le
  rcases Nat.lt_trichotomy j i with e|e|e
  · have a := w.toFocus.inside w.nearest jx (Nat.le_refl _) e (by omega) c
    have := P.lt_of_ne (by omega : P.p j r≠0);omega
  · subst j;exact ⟨rfl,Nat.le_antisymm (w.mp.row_le (by omega) hr) lo⟩
  have d : t<j := Nat.lt_of_not_ge fun g => wall.stop tx w.le e g c
  exact False.elim (h.noMiddle it d (by omega) hr lo small)

theorem far (z : Bed P i t) (ta : t<G.root) (h : Forbidden P i t l) (xl : x≤l) :
    Admissible Q i (G.root-1) U.n (U.n+(l-p)) := by
  have a := w.stage.live.pos;have ax := w.anchor;have it := z.base;have n := w.ux
  have pos := h.positive z.pos it (by omega)
  intro y r ay yn hr lo lt
  rw [←w.rootEq (by omega : i≤G.root)] at lo ⊢
  rcases w.priorOrTip (r := r) yn with e|⟨rfl,k⟩
  · rw [←e] at lo lt
    exact False.elim (h.noMiddle it (by omega : t<y) (by omega) hr lo lt)
  rcases w.tip hr (by omega) (by omega) k with ⟨e,g⟩|⟨j,jx,c,s,v⟩
  · obtain ⟨f,⟨_,_⟩|⟨u,j⟩⟩ := h.avoid (by omega : i<x) xl hr (by omega) (by omega)
    · omega
    obtain ⟨b,close⟩ := g j
    have cut : Wall P G.root x := by rw [u];exact h.right.mono (by omega) (by omega)
    have := close cut
    refine ⟨e.trans f,by omega,Q.control_unique (.inr (by omega)) ?_⟩
    intro m hm
    rw [←b (Nat.le_of_lt hm),P.above_control (by omega : P.control x<m)]
  have e := v (Nat.le_refl _)
  obtain ⟨g,same⟩ := w.along z.pos it (by omega) z.wall h xl jx c hr (by omega) (by omega)
  subst j;omega

theorem outsideRoot (old : Tended P f) (free : f G.root<x) (l0 : p<l)
    (h : Forbidden P G.root (f G.root) l) : FrontSafe Q G.root U.n U.n := by
  have a := w.stage.live.pos
  have ax := w.anchor;have n := w.le;have v := w.stage.lt
  have xl := w.beyond h.right l0
  have wall := old.endAt a (by omega)
  have pos := h.positive a wall.base (by omega)
  have fv := old.soon a v n free w.toCopy
  intro y r ay yn hr lo lt
  rw [←w.rootEq (Nat.le_refl _)] at lo ⊢
  have g := w.width
  rcases Nat.eq_or_lt_of_le yn with u|u
  · subst y
    rcases w.tip hr (by omega) lt (by omega) with ⟨e,g⟩|⟨j,jx,c,_,b⟩
    · obtain ⟨f,⟨_,_⟩|⟨_,k⟩⟩ := h.avoid ax xl hr (by omega) (by omega)
      · omega
      refine ⟨e.trans f,rfl,?_⟩
      intro m hm _
      rw [←(g k).1 (Nat.le_of_lt hm),P.above_control (by omega : P.control x<m)]
      exact Nat.zero_le _
    have eq := b (Nat.le_refl _)
    obtain ⟨v,g⟩ := w.along a wall.base free wall h xl jx c hr (by omega) (by omega)
    subst j
    refine ⟨eq.symm.trans g,rfl,?_⟩
    intro m hm _
    rw [←b (Nat.le_of_lt hm),←w.kept ay]
    exact Nat.le_refl _
  have e := w.fromCopy ay u lt
  exact False.elim (h.noMiddle wall.base (by omega : f G.root<y+d*G.w) (by omega)
    hr (by omega) (by omega))

end GatePatch

end BM.Table
