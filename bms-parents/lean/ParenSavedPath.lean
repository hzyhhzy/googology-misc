import ParenKeepLeft
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A cut at a first-row child preserves its old parent when the
control is 1. Higher controls lead back through the old child. -/
theorem Slide.returnPath (w : Slide X Y a d r) (hx : x≤X.n)
    (c : Chain X 1 x y) (ya : y≤a) (hi : y=a → 1<r) :
    Chain Y 1 (move a d x) y := by
  have t := w.emb.path hx c
  rcases Nat.eq_or_lt_of_le ya with e|e
  · subst y;rw [move_self] at t
    exact t.trans (w.low (hi rfl))
  rw [move_lt e] at t
  exact t

theorem Chart.liftFront (w : Chart X Y i k f) (v : Slide Y Z a d r)
    (ok : a≤i+k+1) (one : a=i+k+1 → r≤1) :
    Chart X Z i (k+d) (move a d ∘ f) := by
  refine ⟨by rw [←Nat.add_assoc];exact w.front_slide v ok one,?_⟩
  intro j hj
  rw [Function.comp_apply,w.shift hj,move_ge (by omega : a≤j+k),Nat.add_assoc]

/-- The comparison at column i can be carried through a larger
prefix. At i only the high rows have to keep their exact parents. -/
structure Positioned (X Y : Table h) (i m k : Nat) (f : Nat → Nat) : Prop
    extends Chart X Y i k f where
  atEnd : f i=i+k
  highRow : ∀ ⦃r⦄, m≤r → 0<r → Y.p (i+k) r=f (X.p i r)

theorem Positioned.slid (w : Positioned X Y i m k f) (v : Slide Y Z a d r)
    (ok : Safe (i+k) m r a) :
    Positioned X Z i m (k+d) (move a d ∘ f) := by
  have le := ok.le
  refine ⟨w.toChart.liftFront v (by omega) (by omega),?_,?_⟩
  · rw [Function.comp_apply,w.atEnd,move_ge le,Nat.add_assoc]
  intro j mj hj
  rw [←Nat.add_assoc,v.row le w.target (by
    intro e;have := v.pos;unfold Safe at ok;omega),w.highRow mj hj]
  rfl

theorem Chart.position (w : Chart X Y a k f) (ai : a<i) (ix : i≤X.n) (m : Nat) :
    Positioned X Y i m k f :=
  ⟨⟨w.through (Nat.le_of_lt ai) ix,fun _ h => w.shift (Nat.lt_trans ai h)⟩,
    w.shift ai,fun _ _ hr => w.outside ai ix hr⟩

theorem Positioned.maskAt (w : Positioned X Y i m k f) :
    Mask (X.take i) (Y.take (i+k)) (m-1) f := by
  have x : (X.take i).n=i := Nat.min_eq_left w.source
  have y : (Y.take (i+k)).n=i+k := Nat.min_eq_left w.target
  refine ⟨w.background,by rw [x,y,w.atEnd],?_⟩
  intro r hr
  rw [x,y,X.take_p (Nat.le_refl _),Y.take_p (Nat.le_refl _),w.highRow (by omega) (by omega)]

/-- The first-row path still reaches the start of the saved
occurrence. Its last column is strictly before the current station. -/
structure Saved (X Y : Table h) (u v b : Nat) (f g : Nat → Nat) : Prop where
  emb : Emb X Y g
  earlier : g X.n<b
  old : ∀ x, x≤u → g x=f x
  chain : Chain Y 1 b (g v)

theorem Saved.slide (w : Saved X Y u v b f g) (s : Slide Y Z a d r)
    (ab : a≤b) (by' : b≤Y.n) :
    Saved X Z u v (b+d) (move a d ∘ f) (move a d ∘ g) := by
  have l := w.earlier
  refine ⟨w.emb.comp s.emb,?_,fun x hx => congrArg (move a d) (w.old x hx),?_⟩
  · exact Nat.lt_of_le_of_lt (move_high _ _ _) (by omega)
  have e := s.emb.path by' w.chain
  rw [move_ge ab] at e
  exact e

theorem Positioned.save (w : Positioned X Y i m k f) (s : Slide Y Z a d r)
    (ab : a≤i+k) (pre : Pre Y Z) (late : Y.n<a+d)
    (uv : u<v) (way : Chain X 1 i v) (start : f v≤a) (high : f v=a → 1<r) :
    Saved X Z u v (i+(k+d)) (move a d ∘ f) f := by
  have vi := way.le
  have c := w.path w.source way
  rw [w.atEnd] at c
  refine ⟨w.toEmb.extend pre,by have := w.bound;omega,?_,?_⟩
  · intro x hx
    have l := w.mono (Nat.lt_of_le_of_lt hx uv) (Nat.le_trans vi w.source)
    rw [Function.comp_apply,move_lt (by omega : f x<a)]
  have g := s.returnPath w.target c start high
  rw [move_ge ab,Nat.add_assoc] at g
  exact g

end BM.Table
