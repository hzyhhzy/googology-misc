import ParenSeries
/-!
Deletion of an arbitrary number of initial copies. If all
copies disappear, a later first-row reference to the old
root can be carried by the surviving sibling.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {c : Nat}

def seriesRule : Rule h := fun P Q c s _ _ _ =>
  ∃ a X Z A Y t m k l f g,
    (c=a ∧ s=h ∨ c=a+1 ∧ s=1) ∧ Series X A Y t m k ∧ Series Z A Y t m l ∧
    Sibling A Y t ∧ Rebase X P t a f ∧ Rebase Z Q t a g ∧ ∀ i, i ≤ t → f i=g i

theorem series_lifts : Lifts (seriesRule (h := h)) := by
  intro P Q U V c s p q z u d j _ _ _ _ data safe _ _ lp lq _ _ _
  obtain ⟨a,X,Z,A,Y,t,m,k,l,f,g,how,w,v,b,x,y,e⟩ := data
  have hp := lp.pos
  have hu : u ≤ a+1 := by have := safe.le;omega
  have hm : u=a+1 → j ≤ 1 := by unfold Safe at safe;omega
  exact ⟨a+d,X,Z,A,Y,t,m,k,l,_,_,by omega,w,v,b,x.front_slide lp hu hm,
    y.front_slide lq hu hm,fun i hi => congrArg (move u d) (e i hi)⟩

variable [R : Rank h]

theorem series_bound : BaseEqual (seriesRule (h := h)) := by
  intro P Q c s p q z slot mp mq _ data
  obtain ⟨a,X,Z,A,Y,t,m,k,l,f,g,how,w,v,b,x,y,e⟩ := data
  apply w.compare v b mp mq x y _ e
  rcases how with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact slot.common
  exact take_same _ x.target y.target (fun _ hi _ => slot.fixed (.inl (by omega)))

theorem Slot.series (slot : Slot P Q c s p q) (mp : P.Marked) (mq : Q.Marked)
    (z : Nat) (le : q+z ≤ Q.n)
    (how : c=a ∧ s=h ∨ c=a+1 ∧ s=1) (w : Series (P.take (p+z)) A Y a m k)
    (v : Series (Q.take (q+z)) A Y a m l) (b : Sibling A Y a) : P ≈ʳ Q :=
  Guard.equal (W := seriesRule) ⟨slot,mp,mq,le,a,_,_,A,Y,a,m,k,l,id,id,how,w,v,b,
    Rebase.id _ (Nat.le_trans w.cut.left w.cut.le),
    Rebase.id _ (Nat.le_trans v.cut.left v.cut.le),fun _ _ => rfl⟩
    series_lifts series_bound

omit R in
theorem Series.empty (y : a ≤ Y.n) (m : Nat) (n : A.n=a+m) : Series Y A Y a m 0 := by
  refine ⟨⟨n,fun _ h => False.elim (by omega)⟩,?_⟩
  rw [Nat.zero_mul,Nat.add_zero]
  exact ⟨Nat.le_refl _,Nat.le_refl _,y,y,rfl,fun _ => rfl,by
    intro u hu hv r hr
    by_cases lt : Y.p (a+u) r ≤ a
    · by_cases le : r ≤ h
      · exact .fixed (.of_le lt le)
      rw [Y.above (by omega : h < r)];exact .fixed (.zero _ _ _)
    exact .inr ⟨Y.p (a+u) r-a,by omega,by omega,by omega⟩⟩

end BM.Table
