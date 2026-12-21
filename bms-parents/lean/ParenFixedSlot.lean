import ParenDeepRank
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Positioned.initial (X : Table h) (e : a≤X.n) (m : Nat) :
    Positioned X X a m 0 id :=
  ⟨⟨.id _ e,fun _ _ => rfl⟩,rfl,fun _ _ _ => rfl⟩

def fixedRule (A B : Table h) (u m : Nat) : Rule h := fun X Y a s _ _ _ =>
  s=m ∧ ∃ k f, a=u+k ∧ Positioned A X u m k f ∧ Positioned B Y u m k f

theorem fixed_lifts : Lifts (fixedRule A B u m) := by
  intro X Y U V a s p q g b d r _ _ _ _ e safe _ _ x y _ _ _
  obtain ⟨rfl,k,f,rfl,left,right⟩ := e
  exact ⟨rfl,k+d,_,Nat.add_assoc _ _ _,left.slid x safe,right.slid y safe⟩

theorem Positioned.common (l : Positioned A X u m k f) (r : Positioned B Y u m k f)
    (e : Slot X Y (u+k) m p q) (old : A.take u=B.take u) :
    X.take (u+k)=Y.take (u+k) := by
  apply take_same _ l.target r.target
  intro i hi s
  by_cases h : Safe (u+k) m s i
  · exact e.fixed h
  unfold Safe at h
  rw [show i=u+k by omega,l.highRow (by omega : m≤s) (by omega),
    r.highRow (by omega : m≤s) (by omega),common_initial old (Nat.le_refl _) s]

variable [R : Rank h]

theorem Slot.fixedRank (e : Slot X Y u m A.n B.n) (mx : X.Marked) (my : Y.Marked)
    (p : Pre A X) (q : Pre B Y) (old : A.take u=B.take u)
    (base : ∀ ⦃U V : Table h⦄ ⦃k : Nat⦄ ⦃f : Nat → Nat⦄, Positioned A U u m k f →
      Positioned B V u m k f → U.take (u+k)=V.take (u+k) → U.Marked → V.Marked → U ≼ʳ V) :
    X ≼ʳ Y := by
  have w : Guard (fixedRule A B u m) X Y u m A.n B.n 0 := by
    refine ⟨e,mx,my,e.ge,?_⟩
    rw [Nat.add_zero,Nat.add_zero,p.take_eq,q.take_eq]
    exact ⟨rfl,0,id,rfl,.initial _ e.left _,.initial _ e.right _⟩
  apply w.rank fixed_lifts
  intro U V a s p q g slot mu mv _ data
  obtain ⟨rfl,k,f,rfl,left,right⟩ := data
  exact base left right (left.common right slot old) mu mv

end BM.Table
