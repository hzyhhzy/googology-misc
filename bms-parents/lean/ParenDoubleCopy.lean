import ParenBudWitness
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Two shifted occurrences, with the middle one wholly in
front of the last. The row-one path must reach the middle. -/
structure DoubleCopy (X V : Table h) (a r d n : Nat) : Prop where
  slide : Slide X V a d r
  pre : Pre X V
  middle : Emb X V (move a n)
  positive : 0<n
  apart : X.n+n<a+d
  low : ∀ ⦃m⦄, m<r → Chain V m (a+n) a
  path : Chain V 1 (a+d) (a+n)

theorem CopyAt.two (w : CopyAt X a r) (h : 1<r) :
    DoubleCopy X (X.fullCopy a r 2) a r (2*(X.n+1-a)) (X.n+1-a) := by
  have v : Pre (X.fullCopy a r 1) (X.fullCopy a r 2) :=
    (X.bud a r).expand_pre (by omega)
  have l := w.le
  refine ⟨w.slide 2,w.pre,w.one.emb.extend v,by omega,by omega,?_,?_⟩
  · intro m hm
    exact (w.one.low hm).pre v (by rw [w.one.len];omega)
  have s := w.live.turn.shiftTerm (w.marked.turn w.live) 0
  rw [w.live.turn_root,w.live.turn_w,w.live.turn_top,w.live.after_turn,w.live.after_turn,
    ←w.live.root_w,w.root,w.width,w.top] at s
  have b := s.low h
  rw [show a+2*(X.n+1-a)=a+(X.n+1-a)+(X.n+1-a) by omega]
  exact b

theorem Slide.again (s : Slide X Y a d r) (t : Slide Y V a n r) :
    Slide X V a (d+n) r := by
  refine ⟨s.pos,s.le,by rw [t.len,s.len,Nat.add_assoc],?_,?_,?_,?_⟩
  · intro i r h;rw [t.old h,s.old h]
  · intro i h
    by_cases q : d=0
    · subst d;rw [Nat.zero_add,t.high h];exact s.high h
    rw [←Nat.add_assoc,t.copy (by omega : a<a+d) (by rw [s.len];have := s.le;omega),
      s.high h,move_lt (X.lt s.pos _)]
  · intro i hi
    have p := t.emb.path (by rw [s.len];have := s.le;omega : a+d≤Y.n) (s.low hi)
    rw [move_ge (by omega : a≤a+d),move_self,Nat.add_assoc] at p
    exact p.trans (t.low hi)
  intro i hi ix j
  rw [←Nat.add_assoc,t.copy (by omega : a<i+d) (by rw [s.len];omega),s.copy hi ix]
  by_cases b : X.p i j<a
  · rw [move_lt b,move_lt b,move_lt b]
  rw [move_ge (by omega : a≤X.p i j),move_ge (by omega : a≤X.p i j+d),
    move_ge (by omega : a≤X.p i j),Nat.add_assoc]

theorem Slide.double (s : Slide X Y a d r) (t : Slide Y V a n r)
    (x : Pre X Y) (y : Pre Y V) (h : 1<r) (l : X.n<a+d) (pos : 0<n) :
    DoubleCopy X V a r (d+n) n := by
  refine ⟨s.again t,x.trans y,t.emb.pre x,pos,by omega,fun _ e => t.low e,?_⟩
  have p := t.emb.path (by rw [s.len];have := s.le;omega : a+d≤Y.n) (s.low h)
  rw [move_ge (by omega : a≤a+d),move_self,Nat.add_assoc] at p
  exact p

end BM.Table
