import BMSlotBook
/-! Transport of a positive external witness for an earlier protected
interval, including the special case of deleting siblings. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Stage.front_fit (w : Stage P C G d) (e : C.n = G.root+d*G.w)
    (hi : i ≤ G.root) (v : OutAt P C i r) :
    OutAt (P.quotient G d) (C.quotient G d) i r := by
  have hr : G.top ≤ r := by
    by_cases l : r < G.top
    · have p := ((w.head_path e l).next (Nat.ne_of_gt (by rw [w.n,e];exact w.lt : G.root < P.n))).le
      have := v.left;omega
    omega
  rw [w.front e,w.base.front e]
  have a := w.head_ready e
  have b := w.base.head_ready e
  have lo := a.lt
  refine ⟨v.row,by rw [raise_n,a.high hr];exact v.src,
    by rw [raise_n,a.high hr];exact v.left,by rw [raise_n,b.high hr];exact v.ref,
    by rw [raise_n,b.high hr];exact v.right,?_⟩
  intro j hj
  rw [raise_n,raise_n]
  rcases Nat.lt_or_ge j G.top with lt|ge
  · rw [P.raise_low _ (Nat.le_of_lt lt),C.raise_low _ (Nat.le_of_lt lt),w.steps.old lo]
  rw [a.high ge,b.high ge,v.low j hj]

theorem Stage.body_fit (w : Stage P C G d) (e : G.root+d*G.w < C.n)
    (hi : i ≤ G.root) (v : OutAt P C i r) :
    OutAt (P.quotient G d) (C.quotient G d) i r := by
  have x := w.deck e
  have z := w.base.deck e
  have o := v.mono hi
  obtain ⟨hp,hc,_,f⟩ := o.projects x z (w.steady e)
  rw [w.body e,w.base.body e]
  exact ⟨f.row,f.src,by rw [P.project_clear x.pos x.av x.endV hp o.row,sink_lt o.left];exact v.left,
    f.ref,by rw [C.project_clear z.pos z.av z.endV hc o.row,sink_lt o.right];exact v.right,
    f.low⟩

theorem Stage.qfit (w : Stage P C G d) (hi : i ≤ G.root) (v : Fits P C i) :
    Fits (P.quotient G d) (C.quotient G d) i := by
  rcases v with e|⟨r,z⟩
  · subst P;exact .inl rfl
  rcases Nat.eq_or_lt_of_le w.left with eq|lt
  · exact .inr ⟨r,w.front_fit eq.symm hi z⟩
  exact .inr ⟨r,w.body_fit lt hi z⟩

end BM.Table
