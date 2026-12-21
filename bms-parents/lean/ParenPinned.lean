import ParenRewind
/-!
Apply the change of parent to all three tables. The
generator's own root is internal, so its turns use the
same cut and the same period.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Slide.pin (w : Slide P Q a d s) (p : Target P n t m u)
    (q : Target Q n t m u) (ha : n≤a) (hs : 0<s) :
    Slide (P.repin n t u) (Q.repin n t u) a d s := by
  have hu := Nat.lt_of_lt_of_le p.lt ha
  have ht := Nat.lt_of_lt_of_le p.before ha
  refine ⟨w.pos,w.le,w.len,fun e => repin_past _ p.pos p.lt (w.old e),?_,?_,?_⟩
  · intro r hr
    rw [Q.repin_new p.pos p.lt (by omega : n≤a+d) (by omega : 0<r),
      P.repin_new p.pos p.lt ha (by omega : 0<r),w.high hr]
  · intro r hr;exact q.chain (by have := w.len;have := w.le;omega) (w.low hr)
  intro i hi hu' r
  by_cases hz : r=0
  · rw [hz,base,base,move_ge (by omega : a≤i-1)];omega
  rw [Q.repin_new p.pos p.lt (by omega : n≤i+d) (by omega : 0<r),
    P.repin_new p.pos p.lt (by omega : n≤i) (by omega : 0<r),w.copy hi hu',
    redirect_move ht hu]

namespace Reel

theorem tg (w : Reel P G n t m i d) (q : Target P n t m u) : Target G n t m u :=
  q.same w.log.fair.toBand (w.log.diff.cutEq (by have := w.startG;have := w.before;omega))

theorem tgRoot (w : Reel P G n t m i d) (q : Target P n t m u) :
    (G.repin n t u).root=G.root := by
  rw [(w.tg q).cut w.live,redirect,if_neg (Nat.ne_of_gt w.ti)]

theorem tgWidth (w : Reel P G n t m i d) (q : Target P n t m u) :
    (G.repin n t u).w=G.w := by unfold Table.w;rw [w.tgRoot q,repin_n]

theorem pinPump (w : Reel P G n t m i d) (q : Target P n t m u) :
    Pre (P.repin n t u) ((G.repin n t u).pump d) := by
  have f := w.tg q
  have l := f.live w.live
  have b : TurnBack G (G.repin n t u) n t m u :=
    ⟨f,w.live,fun _ _ _ => rfl,fun _ _ => rfl,f.top w.live,w.tgRoot q,rfl⟩
  have p : Pre (P.repin n t u) ((G.repin n t u).expand P.n) := by
    have e := ((G.repin n t u).expand P.n).take_pre P.n
    change Pre ((G.repin n t u).roll P.n) _ at e
    rw [b.roll w.width,←w.log.eq] at e;exact e
  have e := p.pull ((G.repin n t u).expand_pre w.turns) (by
    rw [repin_n,l.expand_n,w.tgWidth q,repin_n];have := w.offset;have := w.short;omega)
  rw [l.expand] at e
  exact e.trans (((G.repin n t u).pump d).take_pre _)

end Reel

theorem Bloom.aimed (w : Bloom P n t m i) (q : Target P n t m u) :
    Target (P.capAt i m t) n t m u :=
  q.same w.band (w.crown.earlier (by have := w.lo;have := w.before;omega)).symm

theorem Bloom.atRoot (w : Bloom P n t m i) (q : Target P n t m u) :
    ((P.capAt i m t).repin n t u).root = u := by
  rw [(w.aimed q).cut w.crown.live,w.crown.root,redirect,if_pos rfl]

theorem Bloom.atTop (w : Bloom P n t m i) (q : Target P n t m u) :
    ((P.capAt i m t).repin n t u).top = m :=
  ((w.aimed q).top w.crown.live).trans w.crown.top

end BM.Table
