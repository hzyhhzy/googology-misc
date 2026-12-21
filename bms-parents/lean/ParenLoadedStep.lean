import ParenSavedTree
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Live.depotTwo (w : X.Live) (mx : X.Marked) (n : Nat) :
    Depot (X.expand n) (X.expand 1) (X.expand (n+1+1)) X.root X.n X.top (X.w+X.w) := by
  have a := w.shiftTerm mx n
  have b := w.turn.shiftTerm (mx.turn w) n
  rw [w.turn_root,w.turn_w,w.turn_top,w.after_turn,w.after_turn] at b
  rw [←w.root_w] at b
  refine ⟨X.expand_pre (by omega),?_,a.compose b,?_⟩
  · rw [w.expand_n,Nat.one_mul];have := w.root_w;have := w.npos;omega
  intro r _ hr
  rw [←Nat.add_assoc,w.root_w]
  rw [w.root_w] at b
  exact b.low hr

theorem Loaded.walk (w : Loaded P Q m t u i k f g)
    (l : Crossing P m t u i j d) (pr : Pre (Q.take (d+k-1)) A)
    (c : Stand Q U Y (f u) (j+k) m) : Walk P Y A d j m k (f u) f id := by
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


namespace Loaded
variable [R : Rank h] (w : Loaded P Q m t u i k f g)
include w

theorem step (p : Piece P m t u i P.n d y z s)
    (v : Stand Q (Q.capAt (i+k) m (f u)) V (f u) (P.n+k) m) (n : Nat) :
    V.expand n ≺ʳ Q.capAt (i+k) m (f u) := by
  have c := w.sh
  have r := v.expand c.live (by rw [c.root];omega) (by rw [c.top];intros;omega) n
  obtain ⟨U,F,tr,lt,old,hit⟩ := w.tree p (n+1)
  have en := w.refill
  have e0 := w.loc.atEnd
  have dt' : Depot ((Q.capAt (i+k) m (f u)).expand n) ((Q.capAt (i+k) m (f u)).expand 1)
      ((Q.capAt (i+k) m (f u)).expand (n+1+1)) (f u) (f i) m
      ((Q.capAt (i+k) m (f u)).w+(Q.capAt (i+k) m (f u)).w) := by
    rw [e0,c.width]
    have a := c.live.depotTwo c.mark n
    rw [c.root,c.n,c.top,c.width] at a;exact a
  have en' : Renovate Q ((Q.capAt (i+k) m (f u)).expand 1) (f i) m := by rw [e0];exact en
  have e : Emb (P.take (d+P.offset u i d-1)) Q f := by
    rw [p.startAt,if_neg (by have := w.ui;omega : ¬i=u),Nat.add_sub_cancel,take_all _ (Nat.le_refl _)]
    exact w.loc.toEmb
  exact Below.trans (p.upper e w.mq (c.mark.expand n) (w.loc.toChart.path w.loc.source (w.fromU w.pt))
    en' dt' tr old hit (w.walk p.toCrossing (take_pre _ _) r)
    (Nat.add_sub_of_le r.le) r.slide) lt

theorem terms (p : Piece P m t u i P.n d y z s) (n : Nat) :
    (Q.capAt (P.n+k) m (f u)).expand n ≺ʳ Q.capAt (i+k) m (f u) := by
  induction n generalizing Q k f g with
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
    have j : (move (f u) (P.n+k-f u) ∘ f) u=P.n+k := by
      rw [Function.comp_apply,move_self,Nat.add_sub_of_le v.le]
    rw [←Nat.add_assoc,←Nat.add_assoc,j] at a
    rw [←Nat.add_assoc,j] at b
    have q := w.sh.slidCap v.slide v.mv
    rw [Nat.add_sub_of_le v.le] at q
    have st : Stand Q (Q.capAt (i+k) m (f u))
        (Y.capAt (i+k+(P.n+k-f u)) m (P.n+k)) (f u) (P.n+k) m := by
      have h := w.sh.slid v.slide v.mv
      rw [Nat.add_sub_of_le v.le] at h
      refine ⟨v.le,q,h.mark,?_⟩
      intro x r hx
      rw [h.prior (by have := h.lt;omega : x<i+k+(P.n+k-f u)),v.atPoint hx]
    obtain ⟨l,le⟩ := a.term.2
    have result := le.thenBelow (w.step p st l)
    rw [←c.turnEq v b] at result
    rw [Nat.add_comm n 1,←c.live.expand_add 1 n]
    exact result

theorem upper (p : Piece P m t u i P.n d y z s) :
    Q.capAt (P.n+k) m (f u) ≼ʳ Q.capAt (i+k) m (f u) :=
  .of_terms fun n _ => w.terms p n

end Loaded

end BM.Table
