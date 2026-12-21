import ParenSpan
/-!
Compute the two uncrossed cuts enclosing a requested position.
All later incoming edges, on every row, respect either cut.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Wall.start (P : Table h) (ha : a ≤ P.n) : Wall P a a :=
  ⟨Nat.le_refl _,ha,fun _ _ _ e => e⟩

theorem Wall.endAt (P : Table h) (ha : a ≤ P.n) : Wall P a P.n :=
  ⟨ha,Nat.le_refl _,fun _ e e' => False.elim (Nat.not_lt_of_ge e' e)⟩

theorem Wall.iff_finite : Wall P a z ↔ a ≤ z ∧ z ≤ P.n ∧
    ∀ i < P.n+1, z < i → P.p i 1 ≤ z → P.p i 1 ≤ a :=
  ⟨fun w => ⟨w.base,w.le,fun _ hx hi => w.edge hi (by omega)⟩,
    fun ⟨b,l,e⟩ => ⟨b,l,fun _ i j => e _ (by omega) i⟩⟩

instance : Decidable (Wall P a z) := decidable_of_iff _ Wall.iff_finite.symm

theorem Wall.mono (v : Wall P a z) (l : a ≤ b) (r : b ≤ z) : Wall P b z :=
  ⟨r,v.le,fun _ hi he c => Nat.le_trans (v.edge hi he c) l⟩

theorem Wall.pre (v : Wall P a z) (d : Pre Q P) (h : z ≤ Q.n) : Wall Q a z := by
  refine ⟨v.base,h,?_⟩
  intro i hi hz
  rw [d.eq hz]
  exact v.edge hi (Nat.le_trans hz d.le)

theorem Wall.parent (w : Wall P a z) (mp : P.Marked) (hi : z < i)
    (hi' : i ≤ P.n) (hr : 0 < r) : Safe a h r (P.p i r) ∨ z < P.p i r := by
  by_cases l : z < P.p i r
  · exact .inr l
  left
  by_cases hh : r ≤ h
  · exact .of_le (w.limit mp hi hi' hr (by omega)) hh
  rw [P.above (by omega : h < r)]
  exact .zero _ _ _

def nextWall (P : Table h) (a x : Nat) :=
  first (fun i => decide (x ≤ i ∧ Wall P a i)) P.n

def prevWall (P : Table h) (a x : Nat) :=
  lastHit (fun i => decide (Wall P a i)) (x-1)

structure Segment (P : Table h) (a x d l : Nat) : Prop where
  left : Wall P a d
  right : Wall P a l
  twig : Span P d l
  gt : d < x
  le : x ≤ l

theorem nextWall_le (v : Wall P a j) (hx : 0 < x) (he : x ≤ j) :
    P.nextWall a x ≤ j :=
  ((first.spec (fun i => decide (x ≤ i ∧ Wall P a i)) P.n).2.2 j (by omega) v.le
    (decide_eq_true ⟨he,v⟩)).2

theorem prevWall_ge (v : Wall P a j) (he : j < x) :
    j ≤ P.prevWall a x := by
  by_cases e : j = 0
  · rw [e];omega
  exact lastHit.maximal (f := fun i => decide (Wall P a i)) (by omega) (by omega)
    (decide_eq_true v)

theorem nextWall_spec (P : Table h) (ha : a < x) (hx : x ≤ P.n) :
    x ≤ P.nextWall a x ∧ Wall P a (P.nextWall a x) := by
  let f := fun i => decide (x ≤ i ∧ Wall P a i)
  have t := ((first.spec f P.n).2.2 P.n (by omega) (Nat.le_refl _)
    (decide_eq_true ⟨hx,Wall.endAt P (by omega)⟩)).1
  exact of_decide_eq_true (first.hit t)

theorem prevWall_spec (P : Table h) (ha : a < x) (hx : x ≤ P.n) :
    P.prevWall a x < x ∧ Wall P a (P.prevWall a x) := by
  have e : P.prevWall a x ≤ x-1 := lastHit.le _ _
  have hi := prevWall_ge (Wall.start P (by omega : a ≤ P.n)) ha
  refine ⟨by omega,?_⟩
  by_cases lo : 0 < P.prevWall a x
  · exact of_decide_eq_true (lastHit.hit lo)
  have e : P.prevWall a x = a := by omega
  rw [e]
  exact Wall.start P (by omega)

theorem between_walls (left : Wall P a d) (right : Wall P a l)
    (gt : d < l) (min : ∀ i, d < i → i < l → ¬Wall P a i) :
    Span P d l := by
  have n := right.le
  have lo := left.base
  refine ⟨gt,n,?_⟩
  intro i hi hj
  apply Classical.byContradiction
  intro no
  apply min i hi hj
  refine ⟨by omega,by omega,?_⟩
  intro y hy hy' e
  by_cases f : P.p y 1 ≤ d
  · exact left.edge (by omega) hy' f
  by_cases g : l < y
  · exact right.edge g hy' (by omega)
  exact False.elim (no ⟨y,hy,by omega,by omega,e⟩)

theorem segment (P : Table h) (ha : a < x) (hx : x ≤ P.n) :
    Segment P a x (P.prevWall a x) (P.nextWall a x) := by
  obtain ⟨lo,l⟩ := P.prevWall_spec ha hx
  obtain ⟨hi,r⟩ := P.nextWall_spec ha hx
  refine ⟨l,r,between_walls l r (by omega) ?_,lo,hi⟩
  intro j hj hj' v
  rcases Nat.lt_or_ge j x with s|s
  · have := prevWall_ge v s;omega
  have := nextWall_le v (by omega) s
  omega

theorem Span.take (w : Span P a z) (h : z ≤ i) : Span (P.take i) a z := by
  refine ⟨w.lt,by rw [take_n];have := w.le;omega,?_⟩
  intro j hj hu
  obtain ⟨v,hv,hv',l,r⟩ := w.cross hj hu
  rw [←P.take_p (by omega : v ≤ i)] at l r
  exact ⟨v,hv,hv',l,r⟩

theorem Span.extend (w : Span P a z) (d : Pre P Q) : Span Q a z := by
  refine ⟨w.lt,Nat.le_trans w.le d.le,?_⟩
  intro j hj hu
  obtain ⟨v,hv,hv',l,r⟩ := w.cross hj hu
  rw [d.eq (Nat.le_trans hv' w.le)] at l r
  exact ⟨v,hv,hv',l,r⟩

end BM.Table
