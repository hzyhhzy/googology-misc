import ParenGateFar
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace GatePatch
variable (w : GatePatch P Q x Y Z U C G d p f)
include w

theorem past (ia : i<G.root) (ad : G.root≤l) (wall : Wall P i l) : x≤l := by
  obtain ⟨y,xy,n,c⟩ := w.usedBy
  exact Nat.le_of_not_gt fun h => wall.stop (Nat.lt_of_lt_of_le h xy) n ia ad c

theorem zone (z : Bed P i t) (ta : t<G.root) :
    AllowedZone P Q (G.root-1) G.root p U.n i t := by
  intro l g h
  have ia := Nat.lt_of_le_of_lt z.base ta
  have al : G.root≤l := by omega
  exact .inr ⟨.inl al,w.far z ta h (w.past ia al h.right)⟩

theorem rise : ∃ s, Diff P Q U.n s := by
  obtain ⟨s,e⟩ := w.projected.raised
  have a := w.ux
  have n := w.le
  have g := e.rightExt w.place
  have c ⦃i⦄ (h : i≤U.n) (r : Nat) : Z.p i r=P.p i r := by
    rw [w.fallZ.old (by rw [w.len];omega : i<(P.take x).n),P.take_p (by omega : i≤x)]
  exact ⟨s,g.pos,by omega,g.right,fun i h => w.kept h,fun _ h =>
    (c (Nat.le_refl _) _).symm.trans (g.rows _ h),by rw [←c (Nat.le_refl _)];exact g.lt⟩

theorem startRise (ha : U.n=G.root) :
    ∃ r, G.top<r ∧ Diff P Q G.root r := by
  obtain ⟨r,h⟩ := w.rise
  rw [ha] at h
  exact ⟨r,Nat.lt_of_not_ge (fun a => Nat.ne_of_lt h.lt
    (w.slot.fixed (.of_le (Nat.le_refl _) a))),h⟩

theorem stable (i : Nat) : StableRoot P Q (G.root-1) G.root p U.n i := by
  have eq := Nat.sub_add_cancel w.stage.live.pos
  have g := w.an
  constructor
  · rw [eq];exact fun _ _ => ⟨w.slot.left,w.rootEq (Nat.le_refl _)⟩
  · rw [eq]
    intro y h n _
    rw [←w.place.eq n]
    exact w.projected.line h n
  rw [eq]
  intro _ y r uy n hr hit _
  have a := w.slot.flip.detached.safe uy n hr (by omega)
  have rt := a.limit (by have := w.stage.live.pos;omega) hit
  refine ⟨w.slot.fixed (.of_le (Nat.le_refl _) rt),?_⟩
  rcases Nat.eq_or_lt_of_le g with e|e
  · obtain ⟨s,hs,z⟩ := w.startRise e.symm
    by_cases f : r+1=s
    · rw [f];exact Nat.le_of_lt z.lt
    exact Nat.le_of_eq (z.rows _ (by omega))
  exact Nat.le_of_eq (w.kept e _)

theorem after (z : Bed P i t) (ta : t<G.root) :
    EndAfter P Q (G.root-1) G.root p U.n i t := by
  intro s j u v g _ k
  have l := g.meets k
  have xl := w.past (Nat.lt_of_le_of_lt z.base ta)
    (Nat.le_trans w.slot.left (Nat.le_add_right p v)) g.old.right
  exact ⟨w.stable i,fun _ _ _ n => w.calm (g.old.calm z.watch g.td
    (Nat.lt_of_lt_of_le l w.px) xl) n⟩

end GatePatch

end BM.Table
