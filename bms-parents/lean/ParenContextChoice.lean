import ParenContextRule
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

theorem Piece.decision (p : Piece P m t u i P.n d y z s) (ui : u<i) (A : Table h) :
    Replacement P (P.decideAt m t u i d z s A) m u i := by
  unfold decideAt;dsimp only
  split
  · exact p.replacement ui
  exact p.shortReplacement p.src ui

theorem Context.unused (w : Context P X m t u i)
    (no : ¬UsesAfter X u i P.n) (v : Replacement P A m u i)
    (eq : Mutual (P.capAt P.n m u) A (P.child u P.n-1)) :
    X ≈ʳ X.stitch A P.n := by
  have l := w.ground.lastBase
  have r := w.ground.start
  have v0 := w.det.wall.noUse (Nat.le_of_lt w.ui) no
  have v1 : Wall X (P.child u P.n-1) P.n :=
    ⟨Nat.le_trans l (Nat.sub_le _ _),v0.le,fun _ a b e => Nat.le_trans (v0.edge a b e) r⟩
  have old := w.front.take_eq
  rw [w.endCap.n] at old
  have h := (w.front.small eq.out.ax).symm.trans eq.out.old
  have sl := (v1.detach w.mx).slot eq.out.ay (fun {_ _} b => (common_initial h b.le _).symm)
  apply sl.mutualRank w.mx (w.marked v) (.inl ⟨rfl,rfl⟩)
  rw [old,(X.stitch_pre A P.n).take_eq];exact eq

theorem Piece.contextRank (p : Piece P m t u i P.n d y z s) (w : Context P X m t u i)
    (poll : Poll P m t u i A) :
    X ≈ʳ X.stitch (P.decideAt m t u i d z s A) P.n := by
  have rep := p.decision w.ui A
  have eq := p.decideRank poll w.ui
  by_cases b : UsesAfter X u i P.n
  · refine ⟨p.contextUpper w rep ?_,?_⟩
    · intro U V k f e mu mv l r
      apply eq.out.rank l r _ mu mv
      have a := p.ground.gap p.src w.ui
      exact take_same _ l.target r.target fun _ hx _ => e.past (by omega) _
    unfold decideAt;dsimp only
    split
    · exact p.longBound w (.inl b)
    exact w.bare
  exact w.unused b rep eq

theorem Track.contextRank (w : Track P m t u) (ui : u<P.prevStation m u P.n)
    (e : Pre (P.capAt P.n m u) X) (mx : X.Marked)
    (det : Detached X (P.prevStation m u P.n) m P.n) :
    X ≈ʳ X.stitch (P.chooseAt m t u P.n) P.n ∧
      (X.stitch (P.chooseAt m t u P.n) P.n).Marked := by
  have p := (w.thin (w.previous w.last w.length)).piece
  have v : Context P X m t u (P.prevStation m u P.n) :=
    ⟨w.toRoute,p.src,ui,p.lt,e,mx,det⟩
  exact ⟨p.contextRank v (w.elect p.src),v.marked (p.decision ui _)⟩

end BM.Table
