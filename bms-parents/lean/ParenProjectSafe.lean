import ParenTransmitted
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Forbidden.positive (w : Forbidden P i t l) (hi : 0<i) (it : i≤t) (tl : t<l) :
    0<P.p i 1 := by
  by_cases e : P.p i 1=0
  · have z := P.above (Nat.lt_succ_self h) l
    obtain ⟨_,⟨_,_⟩|⟨_,g⟩⟩ := w.avoid (by omega : i<l) (Nat.le_refl _)
      (by omega : 0<h.succ) (by omega) (by omega)
    · omega
    have := P.control_le l;omega
  omega

namespace ProjectPart
variable (w : ProjectPart P Q x Y Z U C G d)
include w

theorem rootEq (ha : i≤G.root) : P.p i 1=Q.p i 1 :=
  (w.oldRoot (.of_le ha w.stage.live)).symm.trans (w.place.eq (Nat.le_trans ha w.an) _)

theorem kept (h : y<U.n) (r : Nat) : P.p y r=Q.p y r :=
  (w.beforeEnd h _).symm.trans (w.place.eq (Nat.le_of_lt h) r)

theorem atTip (e : Z=P.take x) (v : Transmitted Z U G.root G.top)
    (hr : 0<r) (pos : 0<Q.p U.n r) (small : Q.p U.n r<G.root)
    (head : U.n=G.root → G.top≤r) (up : r≤j) : Q.p U.n j=P.p x j := by
  rw [←w.place.eq (Nat.le_refl _)] at pos small ⊢
  rw [v hr pos small head up,e,w.len,P.take_p (Nat.le_refl _)]

theorem safe (e : Z=P.take x) (v : Transmitted Z U G.root G.top)
    (hi : 0<i) (ha : i≤G.root) (b : Forbidden P i x l) (xl : x<l) :
    FrontSafe Q i U.n U.n := by
  have ax := w.anchor
  have n := w.ux
  have pos := b.positive hi (by omega) xl
  intro y r iy ny hr lo sm
  rw [←w.rootEq ha] at lo ⊢
  by_cases past : y<U.n ∨ y=G.root ∧ r≤G.top
  · have old : P.p y r=Q.p y r := by
      rcases past with u|⟨u,h⟩
      · exact w.kept u r
      subst y
      exact (w.oldRoot (.of_le (Nat.le_refl _) h)).symm.trans (w.place.eq w.an _)
    rw [←old] at lo sm
    obtain ⟨_,⟨_,_⟩|⟨_,_⟩⟩ := b.avoid iy (by omega) hr lo sm <;> omega
  have eq : y=U.n := by omega
  subst y
  have same := fun {j} (h : r≤j) => w.atTip e v hr (by omega) (by omega) (by omega) h
  have g := same (Nat.le_refl _)
  obtain ⟨top,⟨_,lead⟩|⟨_,_⟩⟩ := b.avoid (by omega : i<x) (Nat.le_of_lt xl) hr (by omega) (by omega)
  · exact ⟨g.trans top,rfl,lead.same (fun _ _ => w.kept iy _) (fun _ h => (same (Nat.le_of_lt h)).symm)⟩
  omega

end ProjectPart

end BM.Table
