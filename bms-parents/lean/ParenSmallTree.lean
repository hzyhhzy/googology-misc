import ParenAwait
/-!
A single all-low column over the weak drop. Its successive
terms are the same copied continuations as in the upper
bound, with direct edges in place of the paths in a depot.
-/
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Waiting.depot (w : Waiting X U V n) :
    Depot U (X.expand n) V X.root X.root X.top ((X.pump n).n-X.root) := by
  refine ⟨w.before,?_,w.slide,?_⟩
  · rw [Nat.add_sub_of_le w.le,w.live.expand,drop_n]
    have := (w.live.pump n).npos;omega
  intro r _ hr;rw [Nat.add_sub_of_le w.le];exact w.low hr

theorem Entrant.equalDrop (w : Entrant P Q X U m t u k α f) (sz : X.n=P.n) :
    U.drop=Q.drop := by
  have n : U.n=Q.n := by rw [w.chart.len];have := w.entry.length;omega
  have g := w.drop.take_eq
  rw [drop_n] at g;rw [Table.drop,n];exact g

variable [R : Rank h]

theorem Cabin.restore (c : Cabin P Q X a a m) (e : Renovate Q A a m)
    (mp : P.Marked) (mb : B.Marked) (dpt : Depot P A B a a m d)
    (hm : 1<m) (hh : m≤h) : X ≼ʳ B := by
  have l := c.ab
  have v := c.bh
  have n := c.slide.pos
  have ok : ∀ ⦃x r⦄, x<a ∨ x=a ∧ r<m → A.p x r=P.p x r := by
    intro x r h;rw [dpt.pre.eq (Nat.le_trans (by omega) e.ay),dpt.slide.old h]
  obtain ⟨Y,z⟩ := Cabin.build mp (mb.pre dpt.pre) n c.slide.le e.ay hm hh ok (.refl _)
  apply c.recover z e dpt (Pre.refl _) (Pre.refl _) c.mark mb
  refine ⟨Nat.le_trans v c.pre.le,Nat.le_trans e.ay dpt.pre.le,Nat.le_refl _,Nat.le_refl _,
    by omega,?_,fun _ h => by omega⟩
  intro x r h;rw [←c.pre.eq (Nat.le_trans h.le v),←dpt.pre.eq (Nat.le_trans h.le e.ay),e.same h]

theorem small_under (h0 : X.n=P.n)
    (head : ∀ r, 0<r → r≤m → X.p P.n r=u)
    (pt : P.Station m u j) (uj : u<j) (ok : RoomFor P u α j) (n : Nat) :
    Under P X m t u α j n := by
  induction n with
  | zero =>
    intro Q U k f w
    have c := w.crown pt uj (w.gap pt uj ok)
    rw [expand_zero,w.equalDrop h0]
    exact ((w.restoreDrop pt uj ok).weak (w.mq.take _) (c.mark.expand _)).thenBelow
      (expand_below c.live.npos _)
  | succ n ih =>
    intro Q U k f w
    have s := w.crown pt uj (w.gap pt uj ok)
    have a := w.trunk
    have g := w.length
    have un : U.n=P.n-1+k+1 := by have := w.entry.length;omega
    have pair := a.kind.resolve_right (by
      intro d;have := a.live.lt;rw [d.2] at this;omega)
    have q : Q.drop.n+1=U.n := by rw [drop_n,w.chart.len];omega
    have c : Cabin (U.expand n) Q.drop (U.expand (n+1)) (f u) (f u) m := by
      refine ⟨Nat.le_refl _,by rw [drop_n,w.chart.len];have := w.before;omega,
        ?_,w.mu.expand _,?_,?_⟩
      · rw [←w.equalDrop h0,←expand_zero];exact U.expand_pre (Nat.zero_le _)
      · have z := a.live.shiftTerm w.mu n
        rw [Table.w,pair.1,pair.2] at z;rw [q];exact z
      intro r hr h
      rw [q,a.live.expand_seam (by omega),seam,if_pos (by rw [pair.1];omega : r<U.top),un]
      exact w.tree.movedHead w.entry (head r hr (by omega)) hr
    obtain ⟨T,b,h⟩ := w.defer pt uj ok ih P.n
    have d := b.depot
    rw [s.root,s.top] at d
    exact (c.restore (w.restoreDrop pt uj ok) (w.mu.expand _) b.mv d w.high w.height).thenBelow h

theorem single_under (w : Route P m t u) (pt : P.Station m u j) (uj : u<j) (ok : RoomFor P u α j) (n : Nat) :
    Under P ((P.single m t).repin P.n t u) m t u α j n :=
  small_under (by rw [repin_n,single,bud_n,drop_n];have := w.length;omega)
    (fun _ hr rh => w.unit.real_head (Lex.irrefl _) hr rh) pt uj ok n

end BM.Table
