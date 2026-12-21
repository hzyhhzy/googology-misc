import ParenStretch
/-!
Lower bounds apply to raw trees, before the final choice.
A trial may be moved to the seam following any number of
whole periods.
-/
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Entrant (P Q X U : Table h) (m t u k α : Nat) (f : Nat → Nat) : Prop
    extends Stretch P Q m t u k α f where
  tree : Trunk X P.n u m
  entry : Rebase X U (P.n-1) (P.n-1+k) f
  bg : Q.take (P.n-1+k)=U.take (P.n-1+k)
  mu : U.Marked

theorem Entrant.trunk (w : Entrant P Q X U m t u k α f) :
    Trunk U (P.n-1+k+1) (f u) m := w.tree.moved w.entry w.mu

theorem Entrant.drop (w : Entrant P Q X U m t u k α f) : Pre Q.drop U := by
  have l := w.chart.len
  have u0 := w.length
  rw [Table.drop,show Q.n-1=P.n-1+k by omega,w.bg];exact U.take_pre _

theorem Entrant.shift (w : Entrant P Q X U m t u k α f) (v : Stand A U V (f u) b m)
    (s : Stand A Q Y (f u) b m) :
    Entrant P Y X V m t u (k+(b-f u)) α (move (f u) (b-f u) ∘ f) := by
  refine ⟨w.moved s.slide s.mv,w.tree,?_,?_,v.mv⟩
  · rw [←Nat.add_assoc];exact w.entry.slide v.slide w.before
  rw [←Nat.add_assoc]
  exact s.same v w.bg w.before w.past.target w.entry.target

theorem Live.seamAt (l : X.Live) (r : Nat) :
    X.root+(r+1)*X.w=(X.pump r).n := by
  rw [l.pump_n,Nat.succ_mul];have := l.root_w;omega

theorem Live.seamStand (l : X.Live) (mx : X.Marked) (r : Nat) :
    Stand (X.pump (r+1)) X (X.pump (r+1)) X.root (X.pump r).n X.top := by
  rw [←l.seamAt]
  refine ⟨by omega,?_,mx.pump l _,fun {_ _} _ => rfl⟩
  rw [Nat.add_sub_cancel_left];exact l.slide_pump mx _

theorem Crown.seamCrown (c : Crown Q j m a) (r : Nat) :
    let X := Q.capAt j m a
    Crown (X.pump (r+1)) (X.pump r).n m a := by
  have l := c.live
  have d := l.seamStand c.mark r
  rw [c.root,c.top] at d
  have h := c.lt
  have v := c.row
  exact ⟨d.mv,c.pos,by rw [l.pump_n,c.n];omega,d.bn,c.row,c.hh,d.low (by omega)⟩

theorem Crown.pastSeam (c : Crown Q j m a) (r : Nat) :
    ((Q.capAt j m a).pump (r+1)).take a=Q.take a := by
  apply take_same _ (by rw [c.live.pump_n,c.n];have := c.lt;omega)
    (Nat.le_trans (Nat.le_of_lt c.lt) c.le)
  intro i hi s
  have l := Nat.lt_of_le_of_lt hi c.lt
  rw [pump_old (by rw [c.n];exact l : i<(Q.capAt j m a).n),c.prior l]

theorem Crown.buildSeam (c : Crown Q j m a) (r : Nat) :
    let X := Q.capAt j m a
    let b := (X.pump r).n
    ∃ Y, Stand (X.pump (r+1)) Q Y a b m ∧
      Y.capAt (j+(b-a)) m b=X.pump (r+1) := by
  let X := Q.capAt j m a
  let b := (X.pump r).n
  have t := c.seamCrown r
  obtain ⟨Y,s⟩ := Stand.build t c.mp (Nat.le_trans (Nat.le_of_lt c.lt) c.le) (c.pastSeam r)
  refine ⟨_,s,?_⟩
  have l : Stand (X.pump (r+1)) X (X.pump (r+1)) a b m := by
    have q := c.live.seamStand c.mark r
    rw [c.root,c.top] at q;exact q
  apply Stand.agree _ l
  have e := c.slidCap s.slide s.mv
  have z := c.slid s.slide s.mv
  rw [Nat.add_sub_of_le s.le] at e z
  refine ⟨s.le,e,z.mark,?_⟩
  intro i t hi
  rw [z.prior (Nat.lt_of_le_of_lt (by omega : i≤(X.pump r).n) z.lt),s.atPoint hi]

end BM.Table
