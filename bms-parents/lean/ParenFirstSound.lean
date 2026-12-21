import ParenRowView
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure FirstSound (U : Table h) : Prop where
  first : ∀ ⦃x⦄, x≤U.n → Nearby U x 1
  inside : ∀ ⦃x y⦄, x≤U.n → U.p x 1<y → y≤x → U.p x 1≤U.p y 1

theorem FirstSound.of_common (e : Common U V) (o : V.Ordinary)
    (eq : U.p U.n 1=V.p V.n 1) : FirstSound U := by
  have same (i : Nat) (h : i≤U.n) : U.p i 1=V.p i 1 := by
    rcases Nat.eq_or_lt_of_le h with g|g
    · rw [g,eq,e.len]
    exact e.past g _
  constructor
  · intro x hx
    have f := o.nearby (by rw [←e.len];exact hx : x≤V.n) (by omega : 0<1)
    rw [Nearby,base] at f ⊢
    rw [same x hx]
    exact f.same (fun _ _ h => same _ (by omega))
  intro x y hx lo l
  rw [same x hx] at lo ⊢
  rw [same y (by omega)]
  exact o.inside (by rw [←e.len];exact hx) (.one _ _ _) lo l

theorem Ordinary.firstSound (o : U.Ordinary) : FirstSound U :=
  .of_common (.refl _) o rfl

theorem GateSource.rowSound (w : GateSource P x Y C G d) (hs : G.top=1) :
    FirstSound (P.rowFront x G d) := by
  have c := w.rowTwin hs
  apply FirstSound.of_common c.agree w.stage.proper
  exact c.same (by rw [w.len,w.ny,w.one,P.take_p (Nat.le_refl _)])

theorem Exterior.firstSound (v : Exterior Z C G d r) : FirstSound (Z.quotient G d) := by
  have lt : 1<r := by
    rcases Nat.eq_or_lt_of_le v.left with eq|eq
    · exact Nat.lt_of_le_of_lt (show 1≤G.top from v.live) (v.prevRow eq.symm)
    by_cases e : r=1
    · have g := v.out.right
      rw [e] at g
      have := v.inside_first eq;omega
    have := v.out.row;omega
  exact .of_common v.twin.agree v.base.proper (v.twin.same (v.out.low 1 lt))

theorem FirstSound.calm (w : FirstSound U) (n : y≤U.n) (t : HighTest U i i y) :
    Calm U i y :=
  ⟨fun _ _ h l _ => w.inside n h (Nat.le_of_lt l),
    fun _ _ h l e z c => t (by omega) z h l e c⟩

theorem Projection.before (w : Projection Z U C G d) (lt : y<U.n) (i : Nat) : Calm U i y := by
  have st := w.lower_ok
  have eq : U.drop=(C.quotient G d).lower.drop := by
    rw [w.base.qlive.lower_drop,w.pastQ.drop]
  have o : U.drop.Ordinary := by rw [eq];exact (st.take _).ordinary
  have l : y≤U.drop.n := by rw [drop_n];omega
  exact (o.calm l i).pre (U.take_pre _) l

end BM.Table
