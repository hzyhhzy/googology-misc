import ParenPowerStore
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Piece
variable [R : Rank h]

theorem lowOut (w : Piece P m t u i j d y z s) (lt : s<m) :
    Chain P s z u := by
  have e := (w.power lt).2.1
  exact .step ((w.mp.mono w.src.2.1.le (w.fromU w.src) (by omega : s≤m-1)).squeeze
    e.through.2 e.out)

theorem addCopy (w : Piece P m t u i j d y z s) (lt : s<m)
    (v : Entrant P Q (P.actualTree m t u d z s) U m t u k α f)
    (b : RoundFrame P Q V m t u k α i j d l f)
    (a : Stand Q (forestBase Q U n) A (f u) (f i) m)
    (sp : Spare V A (f i) m (d+k-1)) : U.expand n ≼ʳ V := by
  obtain ⟨g,e,hg⟩ := w.copies lt v n
  have pre : Pre (forestBase Q U n) (U.expand n) := by
    cases n with
    | zero => exact w.baseCopy v 0
    | succ n => exact U.expand_pre (Nat.le_succ _)
  obtain ⟨F,tr⟩ := w.escapingTrail
  obtain ⟨Z,H,slot,pr,mz,rk,ap,hit,last⟩ := b.useTree w tr w.zj e hg pre
    (w.detachChosen.push e (hg u (Nat.le_refl _))) a sp
  have c := w.copyRoot lt v n
  have dz := w.dz
  have di := b.di
  have le := b.stay
  have z0 := b.follow (Nat.le_trans w.zj b.later) (by have := w.tall;omega : 0<s)
    (fun _ => lt) (w.lowOut lt)
  rw [b.chart.shift (by have := b.freeAt;omega : α<z)] at z0
  apply Weak.trans _ rk
  apply ap.project mz c.1 c.2
  · rw [hit];exact (a.low lt).pre pr a.bn
  exact slot.linked (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans w.zj b.later) _)
    b.endAt) (by have := w.tall;omega) (sp.retain pr)
    (.inr ⟨z+k-(d+k-1),by omega,last,by omega⟩) (.fixed (.of_le le (Nat.le_of_lt lt))) z0

theorem powerUnder (w : Piece P m t u i j d y z s) (lt : s<m)
    (pt : P.Station m u l) (jl : j≤l) (ok : RoomFor P u α l)
    (near : u<i → α<i) (ad : α<d) (n : Nat) :
    Under P (P.actualTree m t u d z s) m t u α l n := by
  induction n with
  | zero =>
    intro Q U k f v
    have site : RoundSite P Q m t u k α i j d l f := ⟨v.toStretch,w.toLeg,pt,jl,ok,near,ad⟩
    obtain ⟨A,a⟩ := v.dropStand w.src near
    obtain ⟨V,b,sp,h⟩ := site.initial a
    exact (w.addCopy lt v b (n:=0) a sp).thenBelow h
  | succ n ih =>
    intro Q U k f v
    have site : RoundSite P Q m t u k α i j d l f := ⟨v.toStretch,w.toLeg,pt,jl,ok,near,ad⟩
    obtain ⟨V,b,h⟩ := v.defer pt site.ul ok ih 0
    obtain ⟨fr,r⟩ := site.frame b
    have pre := w.baseCopy v n
    obtain ⟨A,a⟩ := v.atDrop w.src near pre (v.mu.expand n)
    have c := w.copyRoot lt v n
    have live : (U.expand n).Live := by unfold Live;rw [c.1];have := w.tall;omega
    have sp := fr.powerStore a r pre live c.2 (by rw [c.1];exact lt)
    exact (w.addCopy lt v fr (n:=n+1) a sp).thenBelow h

theorem under (w : Piece P m t u i j d y z s) (pt : P.Station m u l)
    (jl : j≤l) (ok : RoomFor P u α l)
    (near : u<i → α<i) (ad : α<d) (n : Nat) : Under P (P.actualTree m t u d z s) m t u α l n := by
  rcases Nat.eq_or_lt_of_le w.sm with e|lt
  · subst s;exact w.returnUnder pt jl ok near ad n
  exact w.powerUnder lt pt jl ok near ad n

end Piece
end BM.Table
