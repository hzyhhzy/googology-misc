import ParenSavedBound
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Before the cut reaches the active first-row child we have
the full translated route. At a later cut we save the left
occurrence and need only the last piece thereafter. -/
def routeRule (P A : Table h) (m u i : Nat) : Rule h := fun X Y b r _ _ _ =>
  r=m ∧ ∃ k f, b=i+k ∧ Positioned (P.capAt P.n m u) X i m k f ∧ Positioned A Y i m k f ∧
    ((Chart (P.capAt P.n m u) X (P.child u P.n-1) k f ∧ Chart A Y (P.child u P.n-1) k f) ∨
      ∃ g, Saved (P.capAt P.n m u) X u (P.child u P.n) b f g)

theorem Crossing.stemTo (w : Crossing P m t u i P.n d) (ui : u<i) :
    Chain (P.capAt P.n m u) 1 i (P.child u P.n) := by
  have c := w.mp.mono (Nat.le_refl _) w.src.2.1 (by have := w.high;omega : 1≤m-1)
  exact (w.child.path.squeeze c (w.child.low c ui)).same fun _ _ hx =>
    w.endCap.prior (Nat.lt_of_le_of_lt hx w.lt) _

theorem Crossing.lifts (w : Crossing P m t u i P.n d) (ui : u<i) (A : Table h) :
    KeepsLeft (routeRule P A m u i) := by
  intro X Y U V b r p q n a l j _ _ _ _ data safe _ _ x y _ _ _ pre late
  obtain ⟨rfl,k,f,rfl,left,right,h⟩ := data
  refine ⟨rfl,k+l,_,Nat.add_assoc _ _ _,left.slid x safe,right.slid y safe,?_⟩
  rcases h with ⟨p0,q0⟩|⟨g,old⟩
  · have v := w.child.gt
    by_cases ok : a≤P.child u P.n-1+k+1 ∧ (a=P.child u P.n-1+k+1 → j≤1)
    · exact .inl ⟨p0.liftFront x ok.1 ok.2,q0.liftFront y ok.1 ok.2⟩
    have e := p0.shift (by omega : P.child u P.n-1<P.child u P.n)
    right;rw [Nat.add_assoc]
    exact ⟨_,left.save x safe.le pre late v (w.stemTo ui) (by omega) (by omega)⟩
  exact .inr ⟨_,old.slide x safe.le left.target⟩

variable [R : Rank h]

def RouteBound (P A : Table h) (m u i : Nat) : Prop :=
  ∀ ⦃X Y k f⦄, Hinge X Y (i+k) m X.n Y.n → X.Marked → Y.Marked →
    Chart (P.capAt P.n m u) X (P.child u P.n-1) k f →
    Chart A Y (P.child u P.n-1) k f → X ≼ʳ Y

theorem Piece.boundRule (p : Piece P m t u i P.n d y z s) (ui : u<i)
    (v : Replacement P A m u i) (base : RouteBound P A m u i) :
    JointBound (routeRule P A m u i) := by
  intro X Y b r a l n e mx my _ data
  obtain ⟨rfl,k,f,rfl,left,right,h⟩ := data
  rcases h with ⟨p0,q0⟩|⟨g,old⟩
  · exact base (.empty left.target right.target (fun {_ _} z => e.fixed z)) mx my p0 q0
  exact p.savedBound ui v e mx left right old

theorem Piece.contextUpper (p : Piece P m t u i P.n d y z s)
    (w : Context P X m t u i) (v : Replacement P A m u i) (base : RouteBound P A m u i) :
    X ≼ʳ X.stitch A P.n := by
  have e := w.change v
  have ui := w.ui
  have a := p.ground.gap p.src ui
  have b := p.lt
  have c := v.before.le
  rw [w.live.n] at c
  have r : Chart (P.capAt P.n m u) (P.capAt P.n m u) (P.child u P.n-1) 0 id :=
    ⟨Rebase.id _ (by rw [p.endCap.n];omega),fun _ _ => rfl⟩
  have l : Chart A A (P.child u P.n-1) 0 id :=
    ⟨Rebase.id _ (by omega),fun _ _ => rfl⟩
  have f := w.front.take_eq
  rw [p.endCap.n] at f
  have j : Joint (routeRule P A m u i) X (X.stitch A P.n) i m P.n A.n 0 := by
    refine ⟨e,w.mx,w.marked v,e.ge,?_⟩
    rw [Nat.add_zero,Nat.add_zero,f,(X.stitch_pre A P.n).take_eq]
    exact ⟨rfl,0,id,rfl,r.position a (by rw [p.endCap.n];omega) m,l.position a c m,.inl ⟨r,l⟩⟩
  exact j.guarded.keepRank (p.lifts ui A) (p.boundRule ui v base)

end BM.Table
