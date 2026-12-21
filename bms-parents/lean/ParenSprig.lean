import ParenPortable
/-!
Coordinates of an active tree. The local and the common
copies differ only at the anchor and at internal addresses.
The row-s edge of the last column is the prescribed control.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

structure Sprig (P X : Table h) (a d z k s : Nat) : Prop where
  pos : 0<a
  lt : a<d
  dz : d≤z
  row : 1<s
  n : X.n=z+k
  old : ∀ ⦃x⦄, x<d+k → ∀ r, X.p x r=P.p x r
  hit : X.p (z+k) s=a
  zero : ∀ ⦃r⦄, s<r → X.p (z+k) r=0
  read : ∀ ⦃x r⦄, d≤x → x≤z → 0<r → (x=z → r<s) → X.p (x+k) r=squash a d k (P.p x r)

namespace Sprig
theorem start (w : Sprig P X a d z k s) : d+k≤X.n := by rw [w.n];have := w.dz;omega
theorem top (w : Sprig P X a d z k s) : X.top=s := by
  apply control_unique
  · right;rw [w.n,w.hit];exact Nat.ne_of_gt w.pos
  intro r hr;rw [w.n,w.zero hr]
theorem live (w : Sprig P X a d z k s) : X.Live := by
  unfold Live;rw [w.top];have := w.row;omega
theorem root (w : Sprig P X a d z k s) : X.root=a := by
  rw [w.live.root_eq,w.top,w.n,w.hit]
theorem copy (w : Sprig P X a d z k s) (dx : d≤x) (xz : x≤z) (hr : 0<r)
    (lo : x=z → r<s) :
    X.p (x+k) r=if P.p x r < d then min a (P.p x r) else P.p x r+k := by
  rw [w.read dx xz hr lo,squash,Nat.min_comm]
theorem low (w : Sprig P X a d z k s) (dx : d≤x) (xz : x≤z) (hr : 0<r)
    (lo : x=z → r<s) (l : P.p x r<a) : X.p (x+k) r=P.p x r := by
  rw [w.read dx xz hr lo,squash_lt w.lt l]
theorem middle (w : Sprig P X a d z k s) (dx : d≤x) (xz : x≤z) (hr : 0<r)
    (lo : x=z → r<s) (l : a≤P.p x r) (g : P.p x r<d) : X.p (x+k) r=a := by
  rw [w.read dx xz hr lo,squash_mid l g]
theorem inner (w : Sprig P X a d z k s) (dx : d≤x) (xz : x≤z) (hr : 0<r)
    (lo : x=z → r<s) (ge : d≤P.p x r) : X.p (x+k) r=P.p x r+k := by
  rw [w.read dx xz hr lo,squash_hi _ _ ge]
theorem oldPart (w : Sprig P X a d z k s) (b : d+k-1≤P.n) :
    X.take (d+k-1)=P.take (d+k-1) :=
  take_same _ (by have := w.start;omega) b (fun _ hi => w.old (by have := w.lt;omega))

end Sprig

theorem Leg.localTree (w : Leg P m t u i j d) (dz : d≤z) (zj : z≤j)
    (tall : 1<s) (c : Crown (P.bough u i d j) (z+P.offset u i d) s i) :
    Sprig P (P.segmentCap u i j d z s) i d z (P.offset u i d) s := by
  refine ⟨w.ip,w.arm.gt,dz,tall,c.n,?_,c.hit,fun _ hr => c.above hr,?_⟩
  · intro x hx r
    unfold segmentCap;rw [c.prior (by omega : x<z+P.offset u i d)]
    exact w.graft.old hx r
  intro x r dx xz hr lo
  unfold segmentCap
  rcases Nat.eq_or_lt_of_le xz with e|l
  · subst x;rw [c.beforeRow (lo rfl),w.read dz zj hr]
  rw [c.prior (by omega : x+P.offset u i d<z+P.offset u i d),w.read dx (Nat.le_trans xz zj) hr]

theorem Leg.full (w : Leg P m t u i j d) :
    Sprig P (P.mounted m u i d j) i d j (P.offset u i d) m :=
  w.localTree w.dj (Nat.le_refl _) w.high w.crown

variable [R : Rank h]
namespace Piece
theorem trimmed (w : Piece P m t u i j d y z s) :
    Sprig P (P.segmentCap u i j d z s) i d z (P.offset u i d) s :=
  w.localTree w.dz w.zj w.tall w.localCrown

theorem virtual (w : Piece P m t u i j d y z s) :
    Sprig P (P.branchTip m t d z s) t d z (P.n-d) s := by
  have g := w.commonTree
  have l := w.dn
  have a := w.dz
  have ht := w.tall
  unfold branchTip;dsimp only
  rcases Nat.eq_or_lt_of_le w.sm with eq|lt
  · rw [if_pos eq]
    have c := (w.commonBloom eq).crown
    have n := P.limb_n m t d z s
    refine ⟨w.pos,g.td,a,ht,c.n,?_,(congrArg ((P.limb m t d z s).capAt (P.limb m t d z s).n m t |>.p (z+(P.n-d))) eq).trans c.hit,?_,?_⟩
    · intro x hx r;rw [c.prior (by omega : x<(P.limb m t d z s).n)]
      exact g.old hx _
    · intro r hr;rw [←n];exact c.above (by omega)
    intro x r dx xz hr lo
    have f : (P.limb m t d z s).p (x+(P.n-d)) r=squash t d (P.n-d) (P.p x r) :=
      g.cell dx xz hr (by have := g.cut;unfold cutRow;rw [if_pos eq];have := w.height;omega)
    rcases Nat.eq_or_lt_of_le xz with e|l
    · subst x;rw [←n,c.beforeRow (by omega : r<m),n];exact f
    rw [c.prior (by omega : x+(P.n-d)<(P.limb m t d z s).n)];exact f
  rw [if_neg (Nat.ne_of_lt lt)]
  have e := (w.power lt).2.1
  have q : cutRow h m s=s := if_neg (Nat.ne_of_lt lt)
  refine ⟨w.pos,g.td,a,ht,rfl,fun _ hx => g.old hx,?_,
    fun _ hr => g.clear (by omega),fun _ _ dx xz hr lo => g.cell dx xz hr (by omega)⟩
  rw [limb,g.cell a (Nat.le_refl _) e.rowPos (by omega),
    squash_mid (Nat.le_trans w.tu e.out) (Nat.lt_trans e.small w.arm.gt)]

end Piece
end BM.Table
