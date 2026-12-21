import ParenWalk
/-!
A prefix comparison that works with every admissible
continuation. Concatenation lets the continuation include
both the stored copy and the chosen tree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Hinge.close (w : Hinge P Q a m X.n Y.n)
    (v : Hinge X Y a m p q) (x : Pre X P) (y : Pre Y Q) :
    Hinge P Q a m p q := by
  have c := w.size
  have d := v.size
  have b := v.le
  have e := v.ge
  have l := x.le
  have g := y.le
  refine ⟨v.left,v.right,by omega,by omega,by omega,w.fixed,?_⟩
  intro j hj jq r hr
  by_cases h : q+j≤Y.n
  · rw [←x.eq (by omega : p+j≤X.n),←y.eq h]
    exact v.tail hj h r hr
  have o := w.tail (by omega : 0<q+j-Y.n) (by omega) r hr
  rw [show X.n+(q+j-Y.n)=p+j by omega,show Y.n+(q+j-Y.n)=q+j by omega] at o
  rcases o with e|⟨z,hz,a,b⟩
  · exact .inl e
  exact .inr ⟨X.n-p+z,by omega,by omega,by omega⟩

variable [R : Rank h]

structure Renovate (X Y : Table h) (a m : Nat) : Prop where
  ax : a≤X.n
  ay : a≤Y.n
  same : ∀ ⦃i r⦄, Safe a (m-1) r i → X.p i r=Y.p i r
  rank : ∀ ⦃P Q⦄, Pre X P → Pre Y Q → Hinge P Q a m X.n Y.n →
    P.Marked → Q.Marked → P ≼ʳ Q

theorem Renovate.refl (X : Table h) (ax : a≤X.n) (m : Nat) : Renovate X X a m := by
  refine ⟨ax,ax,fun {_ _} _ => rfl,?_⟩
  intro P Q x y e _ mq
  exact (e.emb (f:=id) (by rw [x.take_eq,y.take_eq];exact Emb.id X) (fun _ _ => rfl)).rank mq

theorem Provision.renovate (w : Provision P Y i m f)
    (z : Chart P X a k f) (ai : a<i)
    (same : ∀ ⦃x r⦄, Safe (i+k) (m-1) r x → X.p x r=Y.p x r) :
    Renovate X Y (i+k) m := by
  have b := w.bound.2
  rw [z.shift ai] at b
  refine ⟨by rw [z.len];have := w.le;omega,b,same,?_⟩
  intro A B x y e ma mb
  have v : Provision P (B.take Y.n) i m f := by rw [y.take_eq];exact w
  exact v.useChart e ma mb (by rw [x.take_eq];exact z) ai

theorem Cabin.paired (w : Cabin P Q X a b m) (z : Cabin P A Y a b m)
    (e : Renovate Q A b m) : Hinge X Y b m Q.n A.n := by
  have c := w.slide.len
  have d := z.slide.len
  have l := w.slide.le
  have h := w.ab
  have v := w.bh
  have u := z.bh
  refine ⟨v,u,w.pre.le,z.pre.le,by omega,?_,?_⟩
  · intro x r hx
    rw [←w.pre.eq (Nat.le_trans hx.le v),←z.pre.eq (Nat.le_trans hx.le u),e.same hx]
  intro j hj jy r hr
  by_cases one : j=1
  · subst j
    by_cases lo : r<m
    · rw [w.pivot hr lo,z.pivot hr lo];exact .fixed (.of_le (Nat.le_refl _) (by omega))
    have hi := w.slide.high (by omega : m≤r)
    have hi' := z.slide.high (by omega : m≤r)
    rw [Nat.add_sub_of_le (by omega : a≤Q.n+1)] at hi
    rw [Nat.add_sub_of_le (by omega : a≤A.n+1)] at hi'
    rw [hi,hi']
    exact .fixed (.inl (Nat.lt_of_lt_of_le (P.lt w.slide.pos r) h))
  have ax : a<a+j-1 := by omega
  have xp : a+j-1≤P.n := by omega
  have lo := w.slide.copy ax xp r
  have hi := z.slide.copy ax xp r
  rw [show a+j-1+(Q.n+1-a)=Q.n+j by omega] at lo
  rw [show a+j-1+(A.n+1-a)=A.n+j by omega] at hi
  rw [lo,hi]
  by_cases low : P.p (a+j-1) r<a
  · rw [move_lt low,move_lt low];exact .fixed (.inl (by omega))
  have ge := Nat.le_of_not_gt low
  rw [move_ge ge,move_ge ge]
  exact .inr ⟨P.p (a+j-1) r+1-a,by omega,by omega,by omega⟩

end BM.Table
