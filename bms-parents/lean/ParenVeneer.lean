import ParenDepot
/-!
Use just the active part after B. No embedding of the
discarded background into B is needed for this description.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Veneer (X B V : Table h) (q : Nat) (g : Nat → Nat) : Prop where
  pre : Pre B V
  marked : V.Marked
  len : V.n=B.n+(X.n-q)
  row : ∀ ⦃v r⦄, 0<v → q+v≤X.n → 0<r →
    V.p (B.n+v) r=retarget q B.n g (X.p (q+v) r)

theorem Veneer.join (w : Emb (X.take q) B g) (qv : q≤X.n)
    (mx : X.Marked) (mb : B.Marked) : Veneer X B (B.join X q g) q g := by
  have b := w.join qv
  exact ⟨B.join_pre _ _ _,b.marked mx (by rw [join_take];exact mb),rfl,fun {_ _} hv hv' hr =>
    b.row hv hv' hr⟩

theorem Kin.hinge (w : Kin X Y i u m p q) (e : Emb (X.take p) A f)
    (v : Veneer Y B V q g) (old : ∀ x, x<u → f x=g x) (hit : g u=f i)
    (fb : f i≤B.n) (same : ∀ ⦃x r⦄, Safe (f i) (m-1) r x → A.p x r=B.p x r) :
    Hinge (A.join X p f) V (f i) m A.n B.n := by
  have l := w.len
  have d := v.len
  have h := w.ui
  have c := w.uq
  have p0 := w.ip
  have hi : i≤(X.take p).n := by rw [take_n];have := w.px;omega
  have a := e.size hi
  have t := A.join_pre X p f
  refine ⟨a,fb,t.le,v.pre.le,by rw [join_n];omega,?_,?_⟩
  · intro x r b
    rw [←t.eq (Nat.le_trans b.le a),←v.pre.eq (Nat.le_trans b.le fb),same b]
  intro z hz hv r hr
  have y : q+z≤Y.n := by omega
  rw [(e.join w.px).row hz (by omega) hr,v.row hz y hr]
  rcases w.pair hz y hr with ⟨s,b⟩|⟨s,b,r0⟩|⟨z,hz,dx,dy⟩
  · rw [s,retarget_old (by omega : Y.p (q+z) r≤p),retarget_old (by omega : Y.p (q+z) r≤q),
      ←old _ b]
    exact .fixed (.inl (e.mono (by omega) hi))
  · rw [s,b,retarget_old p0,retarget_old c,hit]
    exact .fixed (.of_le (Nat.le_refl _) r0)
  rw [dx,dy,retarget_next hz,retarget_next hz]
  exact .inner hz

variable [R : Rank h]

theorem Piece.raise (w : Piece P m t u i j d y z s)
    (e : Emb (P.take (d+P.offset u i d-1)) Q f)
    (c : Cabin C Q X a (f i) m)
    (v : Walk P Y Q d j m k a f g)
    (hd : a+n=j+k) (sl : Slide C Y a n m) :
    Y ≺ʳ X.join (P.segmentCap u i j d z s) (d+P.offset u i d-1) f := by
  have h : d+P.offset u i d-1≤P.n := by rw [w.startAt];split <;> omega
  have fg : Emb ((P.mounted m u i d j).take (d+P.offset u i d-1)) X f := by
    rw [w.full.oldPart h];exact e.extend c.pre
  have r := v.runway w.toCrossing w.full fg c.pre
  rw [←hd] at r
  have l := w.full.start
  have o := w.arm.gt
  have lt : d+P.offset u i d-1<(P.mounted m u i d j).n := by omega
  have a := fg.join (Nat.le_of_lt lt)
  have mx := a.marked w.mountedMark (by rw [join_take];exact c.mark)
  have top := (a.top_eq lt).trans w.full.top
  have root := a.root_eq lt w.full.live
  rw [w.full.root,retarget_old (by omega : i≤d+P.offset u i d-1)] at root
  exact (c.launch (X.join_pre _ _ _) (by rw [join_n];omega) mx
    (by unfold Live;rw [top];exact w.row) root.symm top sl r).thenWeak (w.restore.join fg c.mark)

end BM.Table
