import ParenChargedTree
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {F G' : Nat → Nat}
theorem Charged.walk (w : Charged P Q A m t u i k f F g)
    (l : Crossing P m t u i j d) (pr : Pre (Q.take (d+k-1)) B)
    (c : Stand Q U Y (F u) (j+k) m) : Walk P Y B d j m k (F u) f id := by
  have id0 := l.arm.gt
  have dj := l.dj
  refine ⟨(Nat.lt_of_lt_of_le w.sh.lt (by omega)),c.bn,?_,fun _ _ => rfl,?_⟩
  · apply Emb.initial
    have eq : Y.take (d+k-1)=Q.take (d+k-1) := by
      apply take_same _ (by have := c.bn;omega) (by rw [w.loc.toChart.len];have := l.jn;omega)
      intro x hx r;exact c.atPoint (.inl (by omega))
    rw [eq];exact pr
  intro x r dx0 xj hr lo
  have xi := Nat.le_trans xj l.jn
  have xv : i<x := by omega
  rw [c.atPoint (by omega : x+k<j+k ∨ x+k=j+k ∧ r<m),w.loc.toChart.outside xv xi hr]
  split
  · exact ⟨by rw [←w.loc.toChart.shift (by omega : i<d)]
              exact w.loc.toChart.mono (by assumption) l.dn,rfl⟩
  exact w.loc.toChart.shift (by omega)


namespace Charged
variable [R : Rank h] (w : Charged P Q A m t u i k f F g)
include w

theorem step (p : Piece P m t u i P.n d y z s)
    (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i)
    (v : Stand Q (Q.capAt (i+k) m (F u)) V (F u) (P.n+k) m) (n : Nat) :
    V.expand n ≺ʳ Q.capAt (i+k) m (F u) := by
  have c := w.sh
  have r := v.expand c.live (by rw [c.root];omega) (by rw [c.top];intros;omega) n
  obtain ⟨U,H,tr,lt,old,hit⟩ := w.tree p slot (n+1)
  have en := w.refill
  have e0 := w.loc.atEnd
  have dt' : Depot ((Q.capAt (i+k) m (F u)).expand n) ((Q.capAt (i+k) m (F u)).expand 1)
      ((Q.capAt (i+k) m (F u)).expand (n+1+1)) (F u) (f i) m
      ((Q.capAt (i+k) m (F u)).w+(Q.capAt (i+k) m (F u)).w) := by
    rw [e0,c.width]
    have a := c.live.depotTwo c.mark n
    rw [c.root,c.n,c.top,c.width] at a;exact a
  have en' : Renovate Q ((Q.capAt (i+k) m (F u)).expand 1) (f i) m := by rw [e0];exact en
  have e : Emb (P.take (d+P.offset u i d-1)) Q f := by
    rw [p.startAt,if_neg (by have := w.ui;omega : ¬i=u),Nat.add_sub_cancel,take_all _ (Nat.le_refl _)]
    exact w.loc.toEmb
  exact Below.trans (p.upper e w.mq (c.mark.expand n) (by rw [w.loc.atEnd];exact c.path)
    en' dt' tr old hit (w.walk p.toCrossing (take_pre _ _) r)
    (Nat.add_sub_of_le r.le) r.slide) lt

theorem terms (p : Piece P m t u i P.n d y z s)
    (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i) (n : Nat) :
    (Q.capAt (P.n+k) m (F u)).expand n ≺ʳ Q.capAt (i+k) m (F u) := by
  induction n generalizing Q k f F g with
  | zero =>
    rw [expand_zero,w.full.dropPre]
    exact (Q.take_pre _).desc.weak.thenBelow ((w.refill.weak w.mq (w.sh.mark.expand _)).thenBelow
      (expand_below w.sh.live.npos _))
  | succ n ih =>
    have c := w.full
    obtain ⟨Y,v⟩ := Stand.build c w.mq (Nat.le_trans (Nat.le_of_lt c.lt) c.le) rfl
    have r := w.slid v.slide v.mv
    have a := ih r
    have b := r.full
    have j : (move (F u) (P.n+k-F u) ∘ F) u=P.n+k := by
      rw [Function.comp_apply,move_self,Nat.add_sub_of_le v.le]
    rw [←Nat.add_assoc,←Nat.add_assoc,j] at a
    rw [←Nat.add_assoc,j] at b
    have q := w.sh.slidCap v.slide v.mv
    rw [Nat.add_sub_of_le v.le] at q
    have st : Stand Q (Q.capAt (i+k) m (F u))
        (Y.capAt (i+k+(P.n+k-F u)) m (P.n+k)) (F u) (P.n+k) m := by
      have h := w.sh.slid v.slide v.mv
      rw [Nat.add_sub_of_le v.le] at h
      refine ⟨v.le,q,h.mark,?_⟩
      intro x r hx
      rw [h.prior (by have := h.lt;omega : x<i+k+(P.n+k-F u)),v.atPoint hx]
    obtain ⟨l,le⟩ := a.term.2
    have result := le.thenBelow (w.step p slot st l)
    rw [←c.turnEq v b] at result
    rw [Nat.add_comm n 1,←c.live.expand_add 1 n]
    exact result

theorem upper (p : Piece P m t u i P.n d y z s)
    (slot : Slot (P.actualTree m t u d z s) A u m (P.n-1) i) :
    Q.capAt (P.n+k) m (F u) ≼ʳ Q.capAt (i+k) m (F u) :=
  .of_terms fun n _ => w.terms p slot n

end Charged

end BM.Table
