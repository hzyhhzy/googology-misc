import ParenRoundFrame
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Stretch.dropLen (w : Stretch P Q m t u k α f) : Q.drop.n=P.n-1+k := by
  rw [drop_n,w.chart.len];have := w.length;omega

theorem Stretch.dropStand (w : Stretch P Q m t u k α f) (pt : P.Station m u i) (ok : u<i → α<i) :
    ∃ A, Stand Q Q.drop A (f u) (f i) m := by
  obtain ⟨Y,y⟩ := w.atStation pt ok
  have l := w.before
  rw [←w.dropLen] at l
  have le : f u≤Q.n-1 := by rw [drop_n] at l;exact l
  exact ⟨_,y.le,y.slide.cut le (Nat.sub_le _ _),y.mv.take _,fun {_ _} h => by
    rw [Y.take_p (by have := y.le;omega),y.atPoint h]⟩

theorem Stand.prefix (v : Stand Q X V a c m) (e : Pre B X) (ab : a≤B.n) :
    Stand Q B (V.take (B.n+(c-a))) a c m := by
  have s := v.slide.cut ab e.le
  rw [e.take_eq] at s
  refine ⟨v.le,s,v.mv.take _,?_⟩
  intro x r hx
  rw [V.take_p (by have := v.le;omega : x≤B.n+(c-a)),v.atPoint hx]

variable [R : Rank h]
namespace RoundFrame

theorem storePrefix (w : RoundFrame P Q V m t u k α i j d l f)
    (a : Stand Q Q.drop A (f u) (f i) m)
    (b : Stand Q X V (f u) (l+k) m) (pre : Pre Q.drop X)
    (bound : Q.drop.n<X.n) (edge : X.p (Q.drop.n+1) 1=f u) :
    Spare V A (f i) m (d+k-1) := by
  have le := w.before
  rw [←w.dropLen] at le
  have h := w.di
  have u0 := w.stay
  have l0 := w.dl
  have sm := b.prefix pre le
  have c : RoundFrame P Q (V.take (Q.drop.n+(l+k-f u))) m t u k α i j d l f := by
    have a0 := sm.bn
    refine ⟨w.toRoundSite,sm.mv,a0,fun {_ _} e => sm.atPoint e,⟨w.det.base,by omega,?_⟩⟩
    intro x r dx hx hr hp
    have p := V.take_pre (Q.drop.n+(l+k-f u))
    rw [p.eq hx] at hp ⊢
    exact w.det.safe dx (Nat.le_trans hx p.le) hr hp
  have sh := c.joinStand a sm
  have n := b.n
  have y : Chain V 1 (Q.drop.n+(l+k-f u)+1) (d+k-1+1) := by
    apply Chain.step
    rw [Nat.add_right_comm Q.drop.n _ 1,b.slide.copy (by omega : f u<Q.drop.n+1) bound,
      edge,move_self,Nat.add_sub_of_le b.le]
    exact w.connect
  have s := Stored.span (y.span (by omega)) w.mv (by omega : d+k-1≤Q.drop.n+(l+k-f u))
    (Nat.lt_succ_self _)
  exact w.spare a (Q.drop_p (by rw [drop_n] at le;have := w.anchor;omega) _) s sh.image
end RoundFrame

theorem RoundSite.initial (w : RoundSite P Q m t u k α i j d l f)
    (a : Stand Q Q.drop A (f u) (f i) m) :
    ∃ V, RoundFrame P Q V m t u k α i j d l f ∧ Spare V A (f i) m (d+k-1) ∧
      V ≺ʳ Q.capAt (l+k) m (f u) := by
  obtain ⟨U,e,b,mu⟩ := w.fresh w.unit.toBallot
  have y : Entrant P Q ((P.single m t).repin P.n t u) U m t u k α f :=
    ⟨w.toStretch,w.unit.trunk,e,b,mu⟩
  have eq : ((P.single m t).repin P.n t u).n=P.n := by
    rw [repin_n,single,bud_n,drop_n];have := w.length;omega
  have un : U.n=Q.drop.n+1 := by rw [w.dropLen];have := e.length;have := w.length;omega
  obtain ⟨V,z,h⟩ := y.defer w.stop w.ul w.room (single_under w.toRoute w.stop w.ul w.room 1) 0
  obtain ⟨v,g⟩ := w.frame z
  have live := y.trunk.live
  have top := y.trunk.kind.resolve_right (by
    intro d;have := live.lt;rw [d.2,un,w.dropLen] at this;omega)
  have pre := U.expand_pre (Nat.zero_le 1)
  rw [expand_zero,y.equalDrop eq] at pre
  refine ⟨V,v,v.storePrefix a g pre (by rw [live.expand_n,un];have := live.wpos;omega) ?_,h⟩
  rw [←un,live.expand_seam (Nat.lt_succ_self 0),seam,if_pos (by rw [top.1];exact w.high : 1<U.top),
    un,w.dropLen,y.trunk.head]


end BM.Table
