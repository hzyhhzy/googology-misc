import ParenCopies
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Stretch.atDrop (w : Stretch P Q m t u k α f) (pt : P.Station m u i) (ok : u<i → α<i)
    (e : Pre Q.drop X) (mx : X.Marked) : ∃ A, Stand Q X A (f u) (f i) m := by
  have b := w.before
  rw [←w.dropLen] at b
  have a : f u≤X.n := Nat.le_trans b e.le
  rcases Nat.eq_or_lt_of_le pt.1 with eq|lt
  · subst i
    refine ⟨X,Nat.le_refl _,by rw [Nat.sub_self];exact .zero _ w.anchor a _,mx,?_⟩
    intro x r hx
    have l : x≤Q.drop.n := by omega
    rw [←e.eq l,Q.drop_p (by rw [drop_n] at l b;have := w.anchor;omega)]
  rw [w.chart.shift (ok lt)]
  apply Stand.build (w.crown pt lt (ok lt)) mx a
  exact ((Q.take_pre (Q.n-1)).small b).symm.trans (e.small b)

namespace RoundFrame

variable [R : Rank h]
theorem powerStore (v : RoundFrame P Q V m t u k α i j d l f)
    (a : Stand Q X A (f u) (f i) m) (r : Stand Q X V (f u) (l+k) m)
    (pre : Pre Q.drop X) (live : X.Live) (root : X.root=f u) (low : X.top<m) :
    Spare V A (f i) m (d+k-1) := by
  have b := v.before
  rw [←v.dropLen] at b
  have eq : X.p (f u) m=Q.p (f u) m := by
    rw [←pre.eq b,Q.drop_p (by rw [drop_n] at b;have := v.anchor;omega)]
  have sh := v.joinStand a r
  have p := v.di
  have d0 := v.dl
  have u0 := v.stay
  have h0 := live.lt
  rw [root] at h0
  have al := a.slide.emb.live live (by rw [move_ge a.slide.le,a.n])
  have ar := a.slide.root_eq h0 live
  rw [root,move_self,Nat.add_sub_of_le a.le] at ar
  have im := sh.imageLower al ar (by rw [a.slide.top_eq h0];exact low) (by omega)
  have vn := r.n
  have vl := r.slide.emb.live live (by rw [move_ge r.slide.le,vn])
  have path := v.mv.first (Nat.le_refl _) (show 0<V.top from vl)
  rw [←vl.root_eq,r.slide.root_eq h0 live,root,move_self,Nat.add_sub_of_le r.le] at path
  exact v.spare a eq (Stored.lower vl v.mv (by omega) (path.trans v.connect)) im

end RoundFrame

namespace Piece
variable [R : Rank h]

theorem copyRoot (w : Piece P m t u i j d y z s) (lt : s<m)
    (v : Entrant P Q (P.actualTree m t u d z s) U m t u k α f) (n : Nat) :
    (U.expand n).top=s ∧ (U.expand n).root=f u := by
  obtain ⟨g,e,hg⟩ := w.copies lt v n
  have p : P.n-1<(P.chosen m t u d z s).n :=
    by have := w.actual.start;have := w.dn;have := w.length;omega
  exact ⟨(e.top_eq p).trans w.actual.top,by rw [←e.root_eq p w.actual.live,
    w.actual.root,hg u (Nat.le_refl _)]⟩

theorem baseCopy (_w : Piece P m t u i j d y z s)
    (v : Entrant P Q (P.actualTree m t u d z s) U m t u k α f) (n : Nat) :
    Pre Q.drop (U.expand n) := by
  have a := v.trunk.start
  rw [←v.dropLen] at a
  refine ⟨by rw [v.trunk.live.expand_n];omega,?_⟩
  intro x hx r;rw [v.drop.eq hx,expand_old (by omega : x<U.n)]

end Piece
end BM.Table
