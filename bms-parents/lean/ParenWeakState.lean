import ParenGroveLaw
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

theorem FreeSkip.repPatch (w : FreeSkip P x b m u f) (r : ReturnCase P x b m u t)
    (a : Replacement (P.inheritAt x m b) U m u b) :
    SkipPatch P (P.stitch U x) x b m u x U.n f := by
  have g := r.context
  have v := g.change a
  have h := g.marked a
  rw [w.lowerCrown.size] at v h
  have e := a.before.trans (P.stitch_pre U x)
  have n := Nat.le_of_eq g.live.n.symm
  have ht := r.topX
  rw [control_take P w.le] at ht
  refine ⟨w,v,h,r.after.wall,Nat.le_of_lt w.free,Nat.le_refl _,.inl ⟨?_,?_,.inl ⟨rfl,ht⟩⟩⟩
  · rw [←e.eq n,g.live.hit]
  intro j l;rw [←e.eq n,g.live.above l]

variable [R : Rank h]
theorem Piece.severed (a : Piece Y m t u b Y.n d y z s) (st : Y.Standard) :
    Severed Y (Y.capAt z s b) b z s := by
  apply Severed.make _ a.tall st a.nearZ
  have := a.tall
  exact ⟨a.mp,a.ip,Nat.lt_of_lt_of_le a.arm.gt a.dz,a.zn,by omega,a.sh,
    .step (a.mp.mono (Nat.le_trans (Y.le _ _) a.zn) a.nearZ (Nat.sub_le s 1))⟩

theorem Transplant.grove (w : Transplant P Q Y U A V x b m u t k y v s) :
    Grove P Q x b m u U.n (b+v) :=
  ⟨w.rc.ub,w.block,w.last,fun _ _ => w.firstIn,fun _ _ => w.external⟩

theorem FreeSkip.longState (w : FreeSkip P x b m u f) (r : ReturnCase P x b m u t)
    (old : MarkedState P f c' N) (same : Y=P.inheritAt x m b) (a : Piece Y m t u b Y.n d y z s) :
    InBounds (P.stitch (Y.prolong m t u d z s (Y.capAt b m u)) x) N := by
  have ar := a.arm.gt
  obtain ⟨k,ed⟩ := Nat.exists_eq_add_of_le (show 1≤d by omega)
  rw [Nat.add_comm] at ed
  subst d
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by have := a.dz;omega : k≤z)
  have o : Y.Standard := by rw [same];exact r.standard
  let U := Y.prolong m t u (k+1) (k+v) s (Y.capAt b m u)
  have rep : Replacement (P.inheritAt x m b) U m u b := by
    rw [←same];exact a.replacement w.ub
  have src : Transplant P (P.stitch U x) Y U (Y.capAt (k+v) s b)
      (Y.actualTree m t u (k+1) (k+v) s) x b m u t k y v s :=
    ⟨r,same,a,a.severed o,rfl,a.prolongSlot w.ub,P.stitch_pre _ _⟩
  exact (w.repPatch r rep).groveState old src.grove ar src.target.2 src.target.1 src.width

omit R in
theorem FreeSkip.shortState (w : FreeSkip P x b m u f) (r : ReturnCase P x b m u t)
    (old : MarkedState P f c' N) :
    InBounds (P.stitch ((P.inheritAt x m b).capAt b m u) x) N := by
  have a := w.repPatch r (r.route0.shortReplacement r.station w.ub)
  rw [r.context.live.n] at a
  exact a.state old

theorem FreeSkip.returnState (w : FreeSkip P x b m u f) (r : ReturnCase P x b m u t)
    (old : MarkedState P f c' N) : InBounds (P.returnStep x b m u t) N := by
  have a := r.lastLeg.piece
  unfold returnStep returnAt
  dsimp only
  split
  · exact w.longState r old rfl a
  unfold decideAt
  dsimp only
  split
  · exact w.longState r old rfl a
  exact w.shortState r old

theorem OpenEdit.state (e : OpenEdit P x f Q) (old : MarkedState P f c' N) : InBounds Q N := by
  cases e with
  | crack w => exact w.state old
  | active w z a h => exact w.activeState old z a h
  | direct w z a _ _ => exact w.directState old z a
  | higher w z d k n h => exact w.higherState old z d k n h
  | last w r => exact w.returnState r old

end BM.Table
