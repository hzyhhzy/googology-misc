import BMGuard
/-!
Context theorem. For any local rule stable under a lifted background,
a rank comparison on the protected prefixes also holds with an arbitrary
common tail obeying the slot restriction. Size is unrestricted.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m g : Nat}
  {P Q U V : Table h} {W : Rule h}

theorem Guard.openAt (w : Guard W P Q a s p q g) (e : q+g < Q.n) :
    OpenRule W P Q := ⟨_,_,_,_,_,w,e⟩

theorem Guard.guarded (w : Guard W P Q a s p q g) : Guarded W P Q :=
  ⟨_,_,_,_,_,w⟩

theorem Slot.outer (w : Slot P Q a s p q) (e : q < Q.n)
    (hl : Q.Live) (hm : Q.Marked) (hu : Q.root ≤ q) : Outer P Q a s p q :=
  ⟨w,e,hl,hm,((w.roots e hl).symm.same hu).2⟩

theorem OpenRule.step (lift : Lifts W) (w : OpenRule W P Q) (hl : Q.Live) :
    P.Live ∧ Path (OpenRule W) P.turn Q.turn := by
  obtain ⟨a,s,p,q,g,w,e⟩ := w
  refine ⟨w.live (by omega) hl,?_⟩
  by_cases cut : q < Q.root
  · exact .one ((w.inner e hl cut).openAt (by rw [turn_n];omega))
  have o := w.outer (by omega) hl w.markQ (by omega)
  exact .trans (.one ((w.first o e).openAt (by have := o.short;omega)))
    (.one ((w.second o lift).openAt (by rw [turn_n];omega)))

theorem OpenRule.drop (w : OpenRule W P Q) : Guarded W P.drop Q.drop := by
  obtain ⟨_,_,_,_,_,d,h⟩ := w
  exact (d.drop h).guarded

theorem OpenRule.path (lift : Lifts W) (w : OpenRule W P Q) (k : Nat) :
    Path (Guarded W) (P.expand k) (Q.expand k) := by
  by_cases hl : Q.Live
  · have hp := (w.step lift hl).1
    rw [hp.expand,hl.expand]
    have f := (Path.one w).pump Live hl (fun _ h => h.turn)
      (fun _ _ e h => OpenRule.step lift e h) k
    exact f.map Table.drop (fun _ _ d => .one d.drop)
  have hn : ¬P.Live := by
    obtain ⟨_,_,_,_,_,d,h⟩ := w
    exact fun a => hl (d.flip.live (by have := d.size;omega) a)
  rw [inert hl,inert hn]
  exact .one w.drop

variable [R : Rank h]

def BaseBound (W : Rule h) : Prop :=
  ∀ ⦃P Q a s p q g⦄, Slot P Q a s p q → P.Marked → Q.Marked → Q.n = q+g →
    W P Q a s p q g → P ≼ʳ Q

theorem Guarded.rank (w : Guarded W P Q) (lift : Lifts W) (base : BaseBound W) :
    P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P with
  | h Q ih =>
    obtain ⟨a,s,p,q,g,w⟩ := w
    rcases Nat.eq_or_lt_of_le w.fits with f|f
    · exact base w.toSlot w.markP w.markQ f.symm (w.exact f.symm)
    apply Weak.of_terms
    intro k _
    have path := (w.openAt f).path lift k
    exact path.bound id (expand_below (by omega : 0 < Q.n) k)
      (fun _ _ hj lt => ih _ lt hj)

theorem Guard.rank (w : Guard W P Q a s p q g) (lift : Lifts W) (base : BaseBound W) :
    P ≼ʳ Q := Guarded.rank w.guarded lift base

end BM.Table
