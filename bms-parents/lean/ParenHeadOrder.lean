import ParenRivalFall
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem GateInput.headAgree (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (fx : x≤f G.root) (e : C.n=G.root+d*G.w) :
    ∀ r, r≤G.top → P.p x r=Y.p x r := by
  cases v with
  | plain _ _ => exact fun _ _ => (P.take_p (Nat.le_refl _) _).symm
  | @lower b m u t z _ _ _ _ =>
    have lt : G.top<m := by
      apply Nat.lt_of_not_ge
      intro le
      have := (z.seamSource w e le).2.1
      have := z.bx;omega
    exact fun _ h => (z.lowerCrown.under (Nat.lt_of_le_of_lt h lt)).symm

theorem GateSource.disorder (w : GateSource P x Y C G d)
    (low : C.n=G.root+d*G.w → ∀ r, r≤G.top → P.p x r=Y.p x r) :
    ¬Ordered (P.take x) G.root := by
  intro o
  rcases Nat.eq_or_lt_of_le w.stage.left with g|g
  · have e := g.symm
    have t : 0<G.top := w.stage.live
    have h := w.breach e (low e)
    have c := w.stage.head_path e (by omega : G.top-1<G.top)
    rw [w.ny] at c
    have ax := w.anchor
    have path : Chain P (G.top-1) x G.root := c.same (by
      intro j _ l
      rcases Nat.eq_or_lt_of_le l with eq|lt
      · rw [eq];exact low e _ (by omega)
      exact (w.old lt _).symm)
    have p : Pair (P.take x) (G.top-1) G.root x := by
      refine ⟨by have := G.top_le;omega,w.stage.live.pos,ax,Nat.le_of_eq w.len.symm,
        path.same (fun _ _ l => P.take_p l _),?_⟩
      rw [P.take_p (Nat.le_of_lt ax),P.take_p (Nat.le_refl _),Nat.sub_add_cancel t,h.same]
    have lead := (o (Nat.le_refl _) p).lead
    apply h.bad
    intro s hs hs'
    rw [←P.take_p (Nat.le_refl x) s,←P.take_p (Nat.le_of_lt ax) s]
    apply lead s (by omega)
    intro j hj l
    rw [P.take_p (Nat.le_refl _),P.take_p (Nat.le_of_lt ax)]
    rcases Nat.eq_or_lt_of_le (by omega : G.top≤j) with he|le
    · rw [←he];exact h.same
    exact hs' _ le l
  apply w.stage.conflict.2
  apply w.via.pairBefore _ _ w.stage.conflict.1 o
  · rw [w.ny,w.len,P.take_p (Nat.le_refl _),w.one]
  rw [w.len,←w.nc];exact g

theorem GateInput.endpoint (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (fx : x≤f G.root) (sc : Screen P G.root (f G.root)) (n : f G.root≤P.n) :
    f G.root=x ∧ Boundary (P.take x) G.root := by
  obtain ⟨o,c⟩ := sc (Nat.lt_of_lt_of_le w.anchor fx)
  rcases Nat.eq_or_lt_of_le fx with e|e
  · rw [←e] at c;exact ⟨e.symm,c⟩
  apply False.elim (w.disorder (v.headAgree w fx) _)
  exact o.pre (Pre.pull (P.take_pre x) (((P.take _).take_pre _).trans (P.take_pre _))
    (by rw [w.len,drop_n,take_n];omega))

end BM.Table
