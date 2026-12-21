import ParenInnerFits
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem OutAt.later (o : OutAt X C i r) (mx : X.Marked) (mc : C.Marked)
    (x : r<X.top) (c : r<C.top) (e : X.p X.n r=C.p C.n r) : OutAt X C i (r+1) := by
  have a : X.Live := by unfold Live;omega
  have b : C.Live := by unfold Live;omega
  have p := Nat.lt_of_lt_of_le a.pos (a.root_le mx x)
  have q := Nat.lt_of_lt_of_le b.pos (b.root_le mc c)
  refine ⟨Nat.succ_pos _,p,Nat.lt_of_le_of_lt (mx.row_le (Nat.le_refl _) (Nat.le_succ _)) o.left,
    q,Nat.lt_of_le_of_lt (mc.row_le (Nat.le_refl _) (Nat.le_succ _)) o.right,?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with l|l
  · rw [l];exact e
  exact o.low _ l

theorem GateSource.exterior (w : GateSource P x Y C G d) (o : OutAt (P.take x) C G.root r)
    (agree : C.n=G.root+d*G.w → ∀ s, s≤G.top → P.p x s=Y.p x s) :
    ∃ j, Exterior (P.take x) C G d j := by
  have mark := w.mp.take x
  have down := w.via.trans w.stage.steps
  by_cases head : C.n=G.root+d*G.w
  · have rs : G.top≤r := by
      apply Nat.le_of_not_gt
      intro e
      have p := w.stage.head_path head e
      rw [w.ny] at p
      have v := (p.next (Nat.ne_of_gt w.anchor)).le
      have lt := o.left
      rw [w.len,P.take_p (Nat.le_refl _),agree head _ (Nat.le_of_lt e)] at lt
      omega
    rcases Nat.eq_or_lt_of_le rs with eq|lt
    · subst r
      have g := (w.breach head (agree head)).high
      have n : G.top<(P.take x).top := by rw [control_take P w.le];exact g
      have same : (P.take x).p (P.take x).n G.top=C.p C.n G.top := by
        rw [w.len,P.take_p (Nat.le_refl _),agree head _ (Nat.le_refl _),←w.ny,
          (w.stage.through head).2 _ (Nat.le_refl _),
          (w.stage.base.through head).2 _ (Nat.le_refl _)]
      exact ⟨G.top+1,w.stage.toOrbit,mark,down,
        o.later mark w.stage.ordinary.marked n (w.stage.high head) same,fun _ => Nat.lt_succ_self _⟩
    exact ⟨r,w.stage.toOrbit,mark,down,o,fun _ => lt⟩
  exact ⟨r,w.stage.toOrbit,mark,down,o,fun g => False.elim (head g)⟩

theorem GateSource.absolute (w : GateSource P x Y C G d) (fit : Fits (P.take x) C G.root)
    (agree : C.n=G.root+d*G.w → ∀ s, s≤G.top → P.p x s=Y.p x s) :
    Flight P x Y (P.take x) C G d := by
  refine ⟨w,⟨?_⟩,.refl _⟩
  rcases fit with eq|⟨r,out⟩
  · rw [eq];exact .inl ⟨w.stage.base,fun _ => .inl rfl⟩
  exact .inr (w.exterior out agree)

end BM.Table
