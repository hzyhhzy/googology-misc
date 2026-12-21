import ParenCopySupply
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Hinge.paste (w : Hinge A B a s p q) (u : Pre A X) (v : Pre B Y)
    (e : Hinge X Y a s A.n B.n) : Hinge X Y a s p q := by
  have l := w.size
  have r := e.size
  have g := w.le
  have h := w.ge
  refine ⟨w.left,w.right,Nat.le_trans g u.le,Nat.le_trans h v.le,by omega,fun t => e.fixed t,?_⟩
  intro i hi hu d hr
  by_cases b : q+i≤B.n
  · rw [←u.eq (by omega : p+i≤A.n),←v.eq b];exact w.tail hi b d hr
  have x := e.tail (by omega : 0<q+i-B.n) (by omega) d hr
  rw [show A.n+(q+i-B.n)=p+i by omega,show B.n+(q+i-B.n)=q+i by omega] at x
  rcases x with a|⟨j,hj,y,z⟩
  · exact .inl a
  exact .inr ⟨B.n-q+j,by omega,by omega,by omega⟩

theorem Hinge.empty (u : a≤X.n) (v : a≤Y.n)
    (e : ∀ ⦃i r⦄, Safe a (s-1) r i → X.p i r=Y.p i r) :
    Hinge X Y a s X.n Y.n :=
  ⟨u,v,Nat.le_refl _,Nat.le_refl _,by omega,fun h => e h,fun _ h => by omega⟩

theorem Hinge.tailPair (w : Hinge X Y a s X.n Y.n) (b : Detached Z a s p)
    (e : ∀ ⦃i r⦄, Safe a (s-1) r i → X.p i r=Z.p i r) :
    Hinge (Z.stitch X p) (Z.stitch Y p) a s X.n Y.n :=
  (b.hinge w.left e).flip.trans (b.hinge w.right (fun {_ _} h => (w.fixed h).symm.trans (e h)))

theorem Detached.later (w : Detached P a m p) (ab : a<b) (bp : b≤p) (r : Nat) :
    Detached P b r p :=
  ⟨bp,w.le,fun _ _ hi hu hr e => .inl (Nat.lt_of_le_of_lt (w.safe hi hu hr e).le ab)⟩

theorem Hinge.appendPre (w : Hinge X Y a s X.n Y.n) (u : Pre A X)
    (v : Pre B Y) (pa : a≤A.n) (pb : a≤B.n) : Hinge A B a s A.n B.n :=
  .empty pa pb (fun {_ _} h => by rw [u.eq (Nat.le_trans h.le pa),
    v.eq (Nat.le_trans h.le pb),w.fixed h])

end BM.Table
