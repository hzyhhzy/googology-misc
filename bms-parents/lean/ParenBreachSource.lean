import ParenSeamBreach
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A lower witness which changes at or before the controlling row
must have inherited that row from a later, exposed column. -/
theorem FreeSkip.seamSource (z : FreeSkip P x b m u f)
    (w : GateSource P x (P.inheritAt x m b) C G d)
    (e : C.n=G.root+d*G.w) (ms : m≤G.top) :
    G.root<b ∧ f G.root<b ∧ P.p b G.top=P.p G.root G.top := by
  have ax := w.anchor
  have c := z.lowerCrown
  have eq := (c.high ms).symm.trans (w.headLow e)
  have ab : G.root≤b := by
    rcases Nat.eq_or_lt_of_le ms with l|l
    · have t := w.stage.head_path e (by have := z.row;omega : m-1<G.top)
      rw [w.ny] at t
      have v : Chain P (m-1) x G.root := t.same (by
        intro j _ h
        rcases Nat.eq_or_lt_of_le h with g|g
        · rw [g];exact (c.under (by have := z.row;omega)).symm
        exact (c.old g _).symm)
      rw [←l] at eq
      exact Nat.le_of_not_gt (fun h => Nat.not_le_of_lt (eq ▸ z.low : P.p G.root m<u)
        (z.latest _ h ax v))
    have t := w.stage.head_path e l
    rw [w.ny] at t
    have v := (t.next (Nat.ne_of_gt ax)).le
    rw [c.high (Nat.le_refl _)] at v
    have := z.low;have := z.ub;omega
  have ne : G.root≠b := by
    intro h
    obtain ⟨r,hr,dif⟩ := w.stage.head_up e
    have t := dif.lt
    rw [(w.stage.head_ready e).high (Nat.le_of_lt hr),w.ny,c.high (by omega : m≤r),
      ←w.prior w.stage.live.lt,h] at t
    omega
  have lt := Nat.lt_of_le_of_ne ab ne
  exact ⟨lt,z.soon w.stage.live.pos lt z.le (z.exposed w.stage.live.pos ab) z.firstPath,eq⟩

theorem GateInput.seam (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (e : C.n=G.root+d*G.w) :
    Breach P G.root G.top x ∨
    ∃ b, G.root<b ∧ f G.root<b ∧ b<x ∧ P.p b G.top=P.p G.root G.top := by
  cases v with
  | plain _ _ => exact .inl (w.breach e fun _ _ => (P.take_p (Nat.le_refl _) _).symm)
  | @lower b m u t z _ _ _ _ =>
    rcases Nat.lt_or_ge G.top m with lt|le
    · exact .inl (w.breach e fun _ h => (z.lowerCrown.under (Nat.lt_of_le_of_lt h lt)).symm)
    obtain ⟨h1,h2,h3⟩ := z.seamSource w e le
    exact .inr ⟨b,h1,h2,z.bx,h3⟩

end BM.Table
