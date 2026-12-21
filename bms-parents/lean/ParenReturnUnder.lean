import ParenRoundUse
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

theorem Piece.oneHead (w : Piece P m t u i j d y z m) (eq : d=z)
    (hr : 0<r) (rh : r≤m) : (P.actualTree m t u d z m).p P.n r=u := by
  have b := w.actual
  rw [w.sameTree rfl,←show d+(P.n-d)=P.n by have := w.dn;omega]
  rcases Nat.eq_or_lt_of_le rh with l|l
  · rw [l];have v := b.hit;rw [←eq] at v ⊢;exact v
  have dy := w.dz
  have g := w.lowerZ l
  rw [←eq] at g
  exact b.middle (Nat.le_refl _) dy hr (fun _ => l) (Nat.le_trans w.ui g)
    (P.lt (by have := w.arm.gt;omega) _)

theorem Piece.returnUnder (w : Piece P m t u i j d y z m)
    (pt : P.Station m u l) (jl : j≤l) (ok : RoomFor P u α l)
    (near : u<i → α<i) (ad : α<d) (n : Nat) :
    Under P (P.actualTree m t u d z m) m t u α l n := by
  have ul := Nat.lt_of_lt_of_le w.uj jl
  rcases Nat.eq_or_lt_of_le w.dz with eq|dz
  · apply small_under _ (fun _ h h' => w.oneHead eq h h') pt ul ok n
    rw [w.sameTree rfl,w.actual.n];have := w.dn;omega
  obtain ⟨g,tr⟩ := w.returningTrail rfl
  have sz : P.n<(P.actualTree m t u d z m).n := by
    rw [w.sameTree rfl,w.actual.n];have := w.dn;omega
  induction n with
  | zero =>
    intro Q U k f v
    have site : RoundSite P Q m t u k α i j d l f := ⟨v.toStretch,w.toLeg,pt,jl,ok,near,ad⟩
    obtain ⟨A,a⟩ := v.dropStand w.src near
    obtain ⟨V,b,sp,lt⟩ := site.initial a
    have e := v.entry
    have free := v.trunk.detached
    rw [w.sameTree rfl,←v.dropLen] at e
    rw [Nat.add_sub_cancel,←v.dropLen] at free
    obtain ⟨Z,F,_,_,mz,rk,ap,_⟩ :=
      b.useTree w tr (Nat.le_refl _) e (fun _ _ => rfl) v.drop free a sp
    rw [expand_zero]
    exact (ap.front.rank mz).thenBelow (rk.thenBelow lt)
  | succ n ih =>
    intro Q U k f v
    have site : RoundSite P Q m t u k α i j d l f := ⟨v.toStretch,w.toLeg,pt,jl,ok,near,ad⟩
    obtain ⟨A,a⟩ := v.dropStand w.src near
    obtain ⟨V,h,lt⟩ := v.defer pt ul ok ih 0
    obtain ⟨b,r⟩ := site.frame h
    have e := v.entry
    have un : Q.drop.n+1<U.n := by rw [v.dropLen];have := e.length;have := w.length;omega
    have pre : Pre Q.drop (U.expand n) := by
      refine ⟨by rw [v.trunk.live.expand_n];omega,?_⟩
      intro x hx r;rw [v.drop.eq hx,expand_old (by omega : x<U.n)]
    have sp := b.storePrefix a r pre (by rw [v.trunk.live.expand_n];omega) (by
      rw [expand_old un,v.dropLen,v.trunk.head])
    have free := v.trunk.detached
    rw [w.sameTree rfl,←v.dropLen] at e
    rw [Nat.add_sub_cancel,←v.dropLen] at free
    obtain ⟨Z,F,slot,pr,mz,rk,ap,_,last⟩ :=
      b.useTree w tr (Nat.le_refl _) e (fun _ _ => rfl) v.drop free a sp
    have l0 := b.di
    have l1 := b.dl
    have l2 := b.stay
    have l3 := b.later
    have l4 := w.dj
    have l5 := sp.base
    have back := sp.retain pr
    have s := slot.translated r.slide w.row l2 (by omega) back
    have j0 := w.actual
    have nd : P.n-1<(P.chosen m t u d z m).n := tr.wide
    have root := e.root_eq nd j0.live
    rw [j0.root] at root
    refine Weak.thenBelow (ap.replay v.trunk.live root.symm ((e.top_eq nd).trans j0.top)
      v.mu mz s (by omega) ?_) (rk.thenBelow lt)
    intro r hr rh
    exact slot.linked b.endAt hr back (.inr ⟨l+k-(d+k-1),by omega,by omega,by omega⟩)
      (.inr ⟨j+k-(d+k-1),by omega,last,by omega⟩) (b.nextPath rh)

end BM.Table
