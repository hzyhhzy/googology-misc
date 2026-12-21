import ParenPin
/-!
A copy of the separating column may already have been made.
All remaining addresses miss the intervening interval.
Find the next cut. If the end controller is exceptional, a later
first-row path ensures that this cut lies strictly farther right.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}


theorem Clone.twin (e : Clone P Q a t) (lt : a < P.n)
    (neg : ¬ P.Except a t) : Twin P Q a t := by
  refine ⟨e.pos,lt,e.len,fun hi => e.old hi,e.tip,fun hi hj => e.copy hi (Nat.le_of_lt hj),?_⟩
  intro r hr
  rw [e.len,e.copy lt (Nat.le_refl _) _ hr,if_neg (fun v => neg v.2)]

def Vacant (P : Table h) (a m : Nat) :=
  ∀ ⦃i⦄, m < i → i ≤ P.n → ∀ ⦃r⦄, 0 < r → P.p i r < a ∨ m ≤ P.p i r

theorem Vacant.through (off : Vacant P a m) (tree : Span P d m)
    (ad : a ≤ d) : Span P d (P.nextWall a m) := by
  have lo := tree.lt
  have endm := tree.le
  obtain ⟨hi,w⟩ := P.nextWall_spec (by omega : a < m) endm
  have up := w.le
  refine ⟨by omega,up,?_⟩
  intro i low high
  by_cases e : i < m
  · obtain ⟨j,jl,jh,hp,hp'⟩ := tree.cross low e
    exact ⟨j,jl,by omega,hp,hp'⟩
  apply Classical.byContradiction
  intro no
  have hit : Wall P a i := by
    refine ⟨by omega,by omega,?_⟩
    intro j ij jn q
    by_cases late : P.nextWall a m < j
    · exact w.edge late jn (by omega)
    have := off (by omega : m < j) jn (by omega : 0 < 1)
    by_cases f : P.p j 1 ≤ a
    · exact f
    exact False.elim (no ⟨j,ij,by omega,by omega,q⟩)
  have := nextWall_le hit (by omega : 0 < m) (by omega)
  omega

theorem take_except (e : (P.take l).Except a t) (hl : l ≤ P.n) (ha : 0 < a) :
    ∃ r, 0 < r ∧ r ≤ t ∧ P.p l r = a := by
  have h : (P.take l).Live := by
    by_cases v : (P.take l).Live
    · exact v
    have := e.1
    rw [root,if_neg v] at this;omega
  have f := e.1
  rw [h.root_eq,take_n,Nat.min_eq_left hl,P.take_p (Nat.le_refl _)] at f
  exact ⟨_,h,e.2,f⟩

theorem Clone.closed_slot (c : Clone P Q a t) (mp : P.Marked) (w : Wall P a l)
    (off : Vacant P a m) (lt : a < m) (ml : m ≤ l) : Slot P Q a t l (l+1) := by
  have eq := c.len
  have up := w.le
  refine ⟨by omega,by omega,up,by omega,by omega,fun e => (c.old e.le _).symm,?_⟩
  intro i hi hn r hr
  have old : l+i ≤ P.n := by omega
  rw [show l+1+i = l+i+1 by omega,c.copy (by omega) old _ hr]
  by_cases le : P.p (l+i) r ≤ l
  · have lo := off (by omega : m < l+i) old hr
    have low : P.p (l+i) r < a := by
      rcases lo with x|x
      · exact x
      have := w.limit mp (by omega) old hr le
      omega
    rw [move_lt low]
    exact .fixed (.inl low)
  rw [move_ge (by omega : a ≤ P.p (l+i) r)]
  exact .inr ⟨P.p (l+i) r-l,by omega,by omega,by omega⟩

theorem Clone.retire (c : Clone P Q a t) (mp : P.Marked)
    (ad : a ≤ d) (db : d < b) (bm : b ≤ m) (ht : 0 < t)
    (hi : P.p b (t+1) = a) (tree : Span P d m) (off : Vacant P a m)
    (hard : (P.take m).Except a t → ∃ y, m < y ∧ y ≤ P.n ∧ Chain P 1 y m) :
    Fenced P Q := by
  have dm := tree.lt
  have len := tree.le
  have ap := c.pos
  let z := P.nextWall a m
  obtain ⟨lo,w⟩ := P.nextWall_spec (by omega : a < m) len
  have zn : (P.take z).n = z := Nat.min_eq_left w.le
  have ex : ¬ (P.take z).Except a t := by
    intro e
    rcases Nat.eq_or_lt_of_le lo with l|l
    · change m = z at l
      rw [←l] at e
      obtain ⟨y,my,yn,cy⟩ := hard e
      exact w.stop (by omega) yn (by omega) lo cy
    obtain ⟨r,hr,_,h⟩ := take_except e w.le ap
    have := off l w.le hr
    unfold z at h;omega
  have tr := off.through tree ad
  have pin : Pin (P.take z) a t d b := by
    change m ≤ z at lo
    refine ⟨ap,ht,ad,db,by omega,by rw [P.take_p (by omega : b ≤ z),hi],
      by rw [zn];exact tr.take (Nat.le_refl _),mp.take _⟩
  exact pin.fenced ((c.cut w.base w.le).twin pin.lt ex) (c.closed_slot mp w off (by omega) lo) mp

end BM.Table
