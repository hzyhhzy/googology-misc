import ParenSelectMarked
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Every point in a private interval carries its right endpoint.
Local comparisons only look to the right of the point. -/
structure Tended (P : Table h) (f : Nat → Nat) : Prop extends ClosedBlocks P f where
  flat : ∀ ⦃i j⦄, 0<i → i<j → j≤f i → j≤P.n → f j=f i
  family : ∀ ⦃i j⦄, 0<i → i<j → j≤f i → j≤P.n → 0<P.p j 1 ∧ f (P.p j 1)=f i
  screen : ∀ ⦃i⦄, 0<i → i≤P.n → Screen P i (f i)

theorem Tended.tree (b : Tended P f) (hi : 0<i) (ij : i<j) (jt : j≤f i) (jn : j≤P.n) :
    Wall P (P.p j 1) (f i) := by
  obtain ⟨s,e⟩ := b.family hi ij jt jn
  rw [←e]
  exact b.endAt s (Nat.le_trans (P.le _ _) jn)

theorem Sown.tended (v : Sown P 0) : Tended P id := by
  refine ⟨v.closed,?_,?_,?_⟩
  · intro i j _ g l;exact False.elim (Nat.not_le_of_lt g l)
  · intro i j _ g l;exact False.elim (Nat.not_le_of_lt g l)
  intro i _ _ h;exact False.elim (Nat.lt_irrefl i h)

theorem Journey.inside (w : Journey P x Y Z C G d f) (v : Tended P f) (fx : x≤f G.root) :
    f G.root=x ∧ Z=P.take x ∧ Wall P G.root x := by
  have n := Nat.le_trans (Nat.le_of_lt w.anchor) w.le
  have pos := w.stage.live.pos
  have cut := v.endAt pos n
  obtain ⟨e,b⟩ := w.input.endpoint w.toGateSource fx (v.screen pos n) cut.le
  rw [e] at cut
  exact ⟨e,w.actual fx b,cut⟩

theorem Wall.extendLeft (w : Wall (P.take x) i j) (z : Wall P i x) :
    Wall P i j := by
  have t := w.le
  rw [take_n] at t
  refine ⟨w.base,by omega,?_⟩
  intro y hy n h
  by_cases l : y≤x
  · rw [←P.take_p l];apply w.edge hy (by rw [take_n];omega)
    rw [P.take_p l];exact h
  exact z.edge (by omega) n (by omega)

def trimCount (P G : Table h) (d : Nat) :=
  lastHit (fun k => decide (Wall P (G.root-1) (G.root-1+k*G.w))) d

theorem Journey.rowOutside (w : Journey P x Y Z C G d f) (v : Tended P f)
    (hs : G.top=1) (no : P.trimCount G d=0) : f G.root<x := by
  apply Nat.lt_of_not_ge
  intro h
  have eq := (w.inside v h).1
  have ax := w.anchor
  have a := w.stage.live.pos
  have n := w.endV
  have cut := v.tree a w.stage.lt (Nat.le_trans n h) (Nat.le_trans n w.le)
  rw [eq,w.copied hs] at cut
  have t := P.lt a 1
  have c := (w.localWall hs).extendLeft (cut.mono (by omega) (by omega))
  have le : d≤P.trimCount G d := lastHit.maximal w.stage.pos (Nat.le_refl _) (decide_eq_true c)
  have := w.stage.pos;omega

end BM.Table
