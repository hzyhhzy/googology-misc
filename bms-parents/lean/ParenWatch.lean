import ParenReturnAt
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Internal nearest-parent tests in a relative component (a,l].
First-row edges to the left of the protected column i are ignored. -/
structure Interior (X : Table h) (i a l : Nat) : Prop where
  first : ∀ ⦃x y⦄, a<x → x≤l → i≤X.p x 1 → a<y → y<x →
    X.p x 1<y → i≤X.p y 1 → X.p x 1≤X.p y 1
  higher : ∀ ⦃x y r⦄, a<x → x≤l → 1<r → i≤X.p x r → X.p x r<y → y<x →
    Chain X (r-1) x y → X.p x r≤X.p y r

/-- The last component with a use above row s. Earlier uses do
not matter. Coordinates refer to the original whole table. -/
structure LastSpan (X : Table h) (i s a l : Nat) : Prop where
  left : Wall X i a
  right : Wall X i l
  span : Span X a l
  hit : ∃ y r, a<y ∧ y≤l ∧ s<r ∧ X.p y r=i
  capped : Capped X i s l

theorem LastSpan.unique (w : LastSpan P i s a l) (d : LastSpan P i s b t) :
    a=b ∧ l=t := by
  obtain ⟨x,r,lo,hi,hr,e⟩ := w.hit
  obtain ⟨y,k,lo',hi',hk,e'⟩ := d.hit
  have xt : x≤t := Nat.le_of_not_gt fun g => d.capped g (Nat.le_trans hi w.right.le) hr e
  have yl : y≤l := Nat.le_of_not_gt fun g => w.capped g (Nat.le_trans hi' d.right.le) hk e'
  have p := w.left.base
  have q := d.left.base
  have u := w.span.force d.right p (by omega)
  have v := d.span.force w.right q (by omega)
  have c : b≤a := Nat.le_of_not_gt fun g => Nat.not_le_of_lt (by omega) (w.span.force d.left p g)
  have j : a≤b := Nat.le_of_not_gt fun g => Nat.not_le_of_lt (by omega) (d.span.force w.left q g)
  omega

/-- The protected range may end at any suitable wall. No column
is referenced from the private part after the end of that part. -/
structure Forbidden (P : Table h) (i f l : Nat) : Prop where
  right : Wall P i l
  after : f≤l
  capped : Capped P i 1 l
  avoid : ∀ ⦃x r⦄, i<x → x≤l → 0<r → P.p i 1≤P.p x r → P.p x r<i →
    P.p x r=P.p i 1 ∧ ((x=f ∧ P.Lead r i x) ∨ (x=l ∧ P.control x=r))

/-- What a black column with private block ending at f promises.
The height is read from external references, so no maximum
or endpoint has to be maintained by the implementation. -/
structure Watch (P : Table h) (i f : Nat) : Prop where
  stem : ∀ ⦃x r⦄, f<x → x≤P.n → 1<r → P.p x r=i →
    0<P.p i 1 ∧ ∀ ⦃s⦄, 0<s → s<r → P.p i s=P.p i 1
  zone : ¬Capped P i 1 f → ∃ l, Forbidden P i f l
  ending : ∀ ⦃s a l⦄, 1<s → f≤a → LastSpan P i s a l →
    P.control l≤s → P.p l (P.control l)=i → 0<P.control l → Interior P i a l

theorem Watch.free (p : Capped P i 1 j) : Watch P i j := by
  refine ⟨fun _ _ h l r e => False.elim (p h l r e),fun h => False.elim (h p),?_⟩
  intro s a l hs ja w
  obtain ⟨x,r,ax,xl,sr,h⟩ := w.hit
  exact False.elim (p (by omega) (Nat.le_trans xl w.right.le) (by omega) h)

end BM.Table
