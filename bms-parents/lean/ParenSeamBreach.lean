import ParenOpeningSpec
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A strict increase in the suffix after the common parent. -/
structure Breach (P : Table h) (a s x : Nat) : Prop where
  same : P.p x s=P.p a s
  bad : ¬ P.Lead s a x
  high : s<P.control x

theorem GateSource.breach (w : GateSource P x Y C G d) (e : C.n=G.root+d*G.w)
    (lo : ∀ r, r≤G.top → P.p x r=Y.p x r) :
    Breach P G.root G.top x := by
  have old (r : Nat) (hr : r≤G.top) : P.p x r=C.lower.p C.lower.n r := by
    rw [lo r hr,←w.ny];exact (w.stage.through e).2 _ hr
  obtain ⟨r,z⟩ := (w.via.trans w.stage.steps).after_live w.stage.critical.live
  rw [w.len] at z
  have u := z.lt
  have n : C.lower.n=x := w.stage.critical.live.lower_n.trans w.nc
  rw [P.take_p (Nat.le_refl _),←n] at u
  have rs : G.top<r := by
    by_cases h : r≤G.top
    · exact False.elim ((Nat.ne_of_gt u) ((congrArg (fun i => P.p i r) n).trans (old r h)))
    omega
  have q (j : Nat) (hj : G.top≤j) : C.lower.p C.lower.n j=P.p G.root j :=
    (w.stage.tail e hj).trans (w.prior w.stage.live.lt j).symm
  rw [q _ (Nat.le_of_lt rs),n] at u
  refine ⟨(old _ (Nat.le_refl _)).trans (q _ (Nat.le_refl _)),?_,?_⟩
  · intro lead
    apply Nat.not_le_of_lt u
    apply lead _ rs
    intro j hj jr
    have l := z.rows j jr
    rw [P.take_p (Nat.le_refl _)] at l
    rw [←l,←n,q j (Nat.le_of_lt hj)]
  by_cases hr : P.control x<r
  · rw [P.above_control hr] at u;omega
  omega

theorem GateSource.copyHigh (w : GateSource P x Y C G d)
    (e : G.root+d*G.w<x) (hr : G.top≤r) :
    P.p (G.root+d*G.w) r=P.p G.root r := by
  rw [←w.old e,←w.old w.anchor]
  exact (w.stage.deck (by rw [w.nc];exact e)).high hr

theorem GateSource.headLow (w : GateSource P x Y C G d)
    (e : C.n=G.root+d*G.w) :
    Y.p x G.top=P.p G.root G.top := by
  rw [←w.old w.anchor,←w.ny];exact (w.stage.head_ready e).mid

end BM.Table
