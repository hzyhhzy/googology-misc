import ParenRootGuard
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Hinge.wallAt (e : Hinge P Q a s p q) (ia : i≤a) (h : Wall P i p) :
    Wall Q i q := by
  have aq := e.right
  refine ⟨by omega,e.ge,?_⟩
  intro x hx n l
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  have f := (e.tail (by omega) n 1 (by omega)).symm.same l
  rw [f.1]
  exact h.edge (by omega) (by have := e.size;omega) (by have := f.2.le;have := e.left;omega)

theorem Hinge.guardRoot (e : Hinge P Q a s p q) (mp : P.Marked) (mq : Q.Marked)
    (ia : i≤a) (h : Wall P i p) (old : Watch P i t) (tp : t≤p) (vq : v≤q)
    (one : P.p i 1=Q.p i 1)
    (late : ∀ ⦃x r⦄, v<x → x≤Q.n → 1<r → Q.p x r=i → q<x)
    (same : ∀ ⦃x r m⦄, q<x → x≤Q.n → 1<r → Q.p x r=i → 0<m → m<r → P.p i m=Q.p i m) :
    RootGuard P Q i t v p q := by
  have link : Link a s p q 0 i i := .fixed (.of_le ia (Nat.zero_le _))
  refine ⟨e.parallel.mirror link h (e.wallAt ia h),mp,mq,old,tp,vq,one,?_,late,same⟩
  intro u r hu hn hr lo
  exact ((e.tail hu hn r hr).symm.same (by have := e.right;omega)).1.symm

theorem Hinge.earlierGuard (e : Hinge P Q a s p q) (mp : P.Marked) (mq : Q.Marked)
    (ia : i<a) (h : Wall P i p) (old : Watch P i t) (tp : t≤p) :
    RootGuard P Q i t q p q :=
  e.guardRoot mp mq (Nat.le_of_lt ia) h old tp (Nat.le_refl _) (e.past ia _)
    (fun _ _ l _ _ _ => l) (fun _ _ _ _ _ _ _ _ _ => e.past ia _)

theorem Slot.shortenBed (w : Slot P Q a h p a) (m : P.Marked) (o : (P.take a).Standard)
    (ia : i≤a) (at0 : a<t) (tp : t≤p) (z : Bed P i t) : Bed Q i a := by
  have wall := z.wall.truncate w.detached.wall (Nat.le_of_lt at0) tp
  have q := w.shortMark m
  have f (r : Nat) : P.p i r=Q.p i r := common_initial w.common ia _
  have g := w.hinge.guardRoot m q ia wall z.watch tp (Nat.le_refl _) (f _)
    (fun _ _ l _ _ _ => l) (fun _ _ _ _ _ _ _ _ _ => f _)
  refine ⟨(z.toLocalBlock.short ia (Nat.le_of_lt at0) o).copy w.common,g.right,g.watch ?_⟩
  intro l pl b x r ix xa hr lo lt
  have ex (r : Nat) : P.p x r=Q.p x r := common_initial w.common xa _
  rw [←f,←ex] at lo ⊢
  rw [←ex] at lt
  obtain ⟨_,⟨e,_⟩|⟨e,_⟩⟩ := b.avoid ix (by omega) hr lo lt <;> omega

end BM.Table
