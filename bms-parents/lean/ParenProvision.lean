import ParenHingeOffer
/-!
Two ways to supply a standard prefix. Either the supplying
table contains a source with a common initial segment, or its
anchor covers a strictly higher positive parent at row m.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Provision (P Q : Table h) (i m : Nat) (f : Nat → Nat) : Prop where
  std : P.Standard
  pos : 0<i
  le : i≤P.n
  row : 0<m
  source :
    (∃ Y g, Y.Marked ∧ i≤Y.n ∧ Y.take i=P.take i ∧ Desc Y P ∧
      Emb Y Q g ∧ ∀ x, x≤i → g x=f x) ∨
    (∃ t, Crown P i m t ∧ P.p i m<t ∧ Emb (P.capAt i m t) Q f)

namespace Provision

theorem grow (w : Provision P Q i m f) (e : Pre Q Y) : Provision P Y i m f := by
  refine ⟨w.std,w.pos,w.le,w.row,?_⟩
  rcases w.source with ⟨X,g,mx,ix,bg,d,v,fix⟩|⟨t,c,l,v⟩
  · exact .inl ⟨_,_,mx,ix,bg,d,v.extend e,fix⟩
  exact .inr ⟨_,c,l,v.extend e⟩

theorem moved (w : Provision P Q i m f) (e : Emb Q Y g) : Provision P Y i m (g ∘ f) := by
  refine ⟨w.std,w.pos,w.le,w.row,?_⟩
  rcases w.source with ⟨X,j,mx,ix,bg,d,v,fix⟩|⟨t,c,l,v⟩
  · exact .inl ⟨_,_,mx,ix,bg,d,v.comp e,fun x hx => by simp only [Function.comp_apply,fix x hx]⟩
  exact .inr ⟨_,c,l,v.comp e⟩

theorem bound (w : Provision P Q i m f) : 0<f i ∧ f i≤Q.n := by
  rcases w.source with ⟨X,j,_,ix,_,_,v,fix⟩|⟨t,c,_,v⟩
  · rw [←fix _ (Nat.le_refl _)]
    exact ⟨v.pos w.pos ix,v.size ix⟩
  exact ⟨v.pos w.pos (Nat.le_of_eq c.n.symm),by have := v.bound;rw [c.n] at this;exact this⟩

variable [R : Rank h]

theorem apply (w : Provision X (Q.take q) i m f) (sl : Hinge P Q a m p q)
    (mp : P.Marked) (mq : Q.Marked) (fa : f i=a)
    (y : Rebase X (P.take p) i a f) (c : Mask (X.take i) (P.take a) (m-1) f) :
    P ≼ʳ Q := by
  have a0 := w.bound.1
  have ax := Nat.le_trans sl.left sl.le
  have ip := w.le
  have n : (X.take i).n=i := Nat.min_eq_left ip
  have n' : (P.take a).n=a := Nat.min_eq_left ax
  rcases w.source with ⟨Y,g,my,iy,bg,d,v,fix⟩|⟨t,z,l,v⟩
  · apply sl.liftDesc mp mq y v _ (fun x hx => (fix _ hx).symm) _ iy bg.symm my d
    · apply sl.frontEmb (by omega)
      intro r hr ge
      have q := c.exact (by omega : m-1<r)
      rw [n',n,P.take_p (Nat.le_refl _),X.take_p (Nat.le_refl _)] at q
      have a' := (v.extend (Q.take_pre _)).edge iy r hr
      rw [fix i (Nat.le_refl _),fa,fix _ (Y.le i r),common_initial bg (Nat.le_refl i)] at a'
      rw [q];exact a'
    intro lt
    rw [←fa,←fix _ (Nat.le_refl _)]
    exact v.mono (Nat.lt_succ_self _) lt
  apply sl.liftOffer mp mq (by omega) w.row z.mark (z.offer w.std l) (f:=f) _
    (by rw [z.n];exact fa) _ _ (z.oldBack w.std.ordinary l)
  · exact (v.extend (Q.take_pre _)).cut (Q.take_pre _)
      (by rw [z.n,fa];exact Nat.le_of_eq (Nat.min_eq_left (Nat.le_trans sl.right sl.ge)).symm)
  · rw [z.n];exact y
  rw [z.n];exact c

theorem useChart (w : Provision X (Q.take q) i m f)
    (sl : Hinge P Q (i+k) m p q) (mp : P.Marked) (mq : Q.Marked)
    (z : Chart X (P.take p) a k f) (ai : a<i) : P ≼ʳ Q := by
  apply w.apply sl mp mq (z.shift ai) (z.through (Nat.le_of_lt ai) w.le)
  have c := (z.frontAt (Nat.le_of_lt ai) w.le).mask
    (by rw [take_n,Nat.min_eq_left w.le];exact ai) (m-1)
  rw [take_take,Nat.min_eq_right sl.left] at c;exact c

end Provision
end BM.Table
