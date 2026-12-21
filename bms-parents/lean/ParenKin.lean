import ParenActual
/-!
Two copies of the same active tree. Internal addresses
translate and the current station becomes the old anchor.
All earlier addresses are retained.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

def Cousin (i u m p q r a b : Nat) :=
  (a=b ∧ b<u) ∨ (a=i ∧ b=u ∧ r≤m) ∨ ∃ v, 0<v ∧ a=p+v ∧ b=q+v

structure Kin (X Y : Table h) (i u m p q : Nat) : Prop where
  ui : u≤i
  ip : i≤p
  uq : u≤q
  px : p≤X.n
  qy : q≤Y.n
  len : X.n-p=Y.n-q
  pair : ∀ ⦃v r⦄, 0<v → q+v≤Y.n → 0<r →
    Cousin i u m p q r (X.p (p+v) r) (Y.p (q+v) r)

theorem Cousin.map (c : Cousin i u m p q r a b)
    (ui : u≤i) (ip : i≤p) (uq : u≤q) (old : ∀ x, x<u → f x=g x) (root : f i=g u) (n : Nat) :
    retarget p n f a=retarget q n g b := by
  rcases c with ⟨rfl,l⟩|⟨rfl,rfl,_⟩|⟨v,hv,rfl,rfl⟩
  · rw [retarget_old (by omega : a≤p),retarget_old (by omega : a≤q),old _ l]
  · rw [retarget_old ip,retarget_old uq,root]
  rw [retarget_next hv,retarget_next hv]

theorem Kin.identify (w : Kin X Y i u m p q)
    (e : Rebase X A p n f) (a : Rebase Y B q n g) (fix : A.take n=B.take n)
    (old : ∀ x, x<u → f x=g x) (root : f i=g u) : A=B := by
  have b := w.len
  have l := e.length
  have h := a.length
  have px := w.px
  have qy := w.qy
  refine Table.ext (by omega) ?_
  intro x _ hx r hr _
  by_cases xn : x≤n
  · exact common_initial fix xn _
  obtain ⟨v,eq⟩ := Nat.exists_eq_add_of_le (by omega : n≤x)
  have hv : 0<v := by omega
  have xu : p+v≤X.n := by omega
  have yu : q+v≤Y.n := by omega
  rw [eq,e.row hv xu hr,a.row hv yu hr]
  rcases w.pair hv yu hr with ⟨h,b⟩|⟨h,b,_⟩|⟨z,hz,c,d⟩
  · rw [h,old _ b]
  · rw [h,b,root]
  rw [c,d,e.index hz (by have := X.le (p+v) r;omega),
    a.index hz (by have := Y.le (q+v) r;omega)]

theorem Kin.join (w : Kin X Y i u m p q)
    (e : Emb (X.take p) A f) (a : Emb (Y.take q) A g)
    (old : ∀ x, x<u → f x=g x) (root : f i=g u) :
    A.join X p f=A.join Y q g := by
  refine w.identify (e.join w.px) (a.join w.qy) (by rw [join_take,join_take]) ?_ ?_
  · intro x hx
    have := w.ui;have := w.ip;have := w.uq
    rw [retarget_old (by omega : x≤p),retarget_old (by omega : x≤q),old _ hx]
  rw [retarget_old w.ip,retarget_old w.uq,root]

variable [R : Rank h]
namespace Piece
theorem cousin (w : Piece P m t u i j d y z s) (dx : d≤x) (xz : x≤z) (hr : 0<r) :
    Cousin i u m (d+P.offset u i d-1) (P.n-1) r
      ((P.segmentCap u i j d z s).p (x+P.offset u i d) r)
      ((P.chosen m t u d z s).p (x+(P.n-d)) r) := by
  have a := w.trimmed
  have b := w.actual
  by_cases lo : x=z → r<s
  · rcases w.clean dx xz hr lo with l|f|f
    · have q := w.tu;have := w.ui
      rw [a.low dx xz hr lo (by omega),b.low dx xz hr lo (by omega)]
      exact .inl ⟨rfl,by omega⟩
    · rw [a.middle dx xz hr lo (by omega) (by rw [f];exact w.arm.gt),
        b.middle dx xz hr lo (by rw [f];exact w.ui) (by rw [f];exact w.arm.gt)]
      refine .inr (.inl ⟨rfl,rfl,?_⟩)
      rcases Nat.eq_or_lt_of_le xz with e|l
      · have := lo e;have := w.sm;omega
      exact w.ceiling dx (Nat.lt_of_lt_of_le l w.zj) hr f
    rw [a.inner dx xz hr lo f,b.inner dx xz hr lo f]
    have := w.dn;have := w.arm.gt
    exact .inr (.inr ⟨P.p x r-d+1,by omega,by omega,by omega⟩)
  have eq : x=z := by omega
  subst x
  rcases Nat.eq_or_lt_of_le (by omega : s≤r) with e|l
  · subst r;rw [a.hit,b.hit];exact .inr (.inl ⟨rfl,rfl,w.sm⟩)
  rw [a.zero l,b.zero l];exact .inl ⟨rfl,w.up⟩

theorem kin (w : Piece P m t u i j d y z s) :
    Kin (P.segmentCap u i j d z s) (P.chosen m t u d z s)
      i u m (d+P.offset u i d-1) (P.n-1) := by
  have b := w.length
  have f := w.arm.gt
  have h := w.dz
  have n := w.dn
  have p := w.trimmed.n
  have q := w.actual.n
  refine ⟨w.ui,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro v r hv ey hr
  have c := w.cousin (by omega : d≤d-1+v) (by omega) hr
  rw [show d-1+v+P.offset u i d=d+P.offset u i d-1+v by omega,
    show d-1+v+(P.n-d)=P.n-1+v by omega] at c
  exact c

end Piece
end BM.Table
