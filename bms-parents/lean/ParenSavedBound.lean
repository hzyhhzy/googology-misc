import ParenLoadedStep
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Crown.prefixOf (w : Crown P i m u)
    (hi : i≤Y.n) (old : ∀ ⦃x r⦄, x<i ∨ x=i ∧ r<m → P.p x r=Y.p x r)
    (atM : Y.p i m=u) (clear : ∀ r, m<r → Y.p i r=0) : Pre (P.capAt i m u) Y := by
  refine ⟨by rw [w.n];exact hi,?_⟩
  intro x hx r
  rw [w.n] at hx
  rcases Nat.eq_or_lt_of_le hx with e|l
  · subst x
    rcases Nat.lt_trichotomy r m with a|a|a
    · rw [w.beforeRow a,old (.inr ⟨rfl,a⟩)]
    · rw [a,w.hit,atM]
    rw [w.above a,clear _ a]
  rw [w.prior l,old (.inl l)]

theorem Piece.savedBound [R : Rank h] (p : Piece P m t u i P.n d y z s)
    (ui : u<i) (v : Replacement P A m u i)
    (e : Hinge X Y (i+k) m x b) (mx : X.Marked)
    (r : Positioned (P.capAt P.n m u) X i m k f) (l : Positioned A Y i m k f)
    (old : Saved (P.capAt P.n m u) X u (P.child u P.n) (i+k) f g) :
    X ≼ʳ Y := by
  have ip := p.lt
  obtain ⟨Q,q,eq,dr⟩ := p.uncap (Nat.le_of_lt ui) ip r.toChart mx
  have len := q.chart.len
  have bg : X.take (i+k)=Q.take (i+k) := by
    change X.take (X.n-1)=Q.take (Q.n-1) at dr
    have x0 := r.len;rw [p.endCap.n] at x0
    rw [x0,len] at dr
    exact same_pre dr (by omega)
  have pos : Positioned P Q i m k f :=
    ⟨q.chart,r.atEnd,fun {_} h hr => by
      rw [←common_initial bg (Nat.le_refl _),r.highRow h hr,p.endCap.prior ip]⟩
  have o : Saved (P.capAt P.n m u) Q u (P.child u P.n) (i+k) f g := by
    have pre : Pre (X.take (i+k)) Q := .by_take bg
    have h := old.earlier
    exact ⟨(old.emb.cut (X.take_pre _) (by rw [take_n];have := r.target;omega)).extend pre,
      h,old.old,old.chain.same (fun _ _ hx => (common_initial bg hx _).symm)⟩
  have w : Loaded P Q m t u i k f g := ⟨p.toRoute,pos,q.mq,p.src,ui,ip,o⟩
  have c := p.ground.origin p.src ui
  have j : i≤(P.capAt i m u).n := Nat.le_of_eq c.n.symm
  have h := p.high
  have b' : Pre (Q.capAt (i+k) m (f u)) Y := by
    apply w.sh.prefixOf l.target
    · intro a r hr
      rw [←common_initial bg (by omega : a≤i+k),e.fixed (by unfold Safe;omega : Safe (i+k) (m-1) r a)]
    · rw [l.highRow (Nat.le_refl _) p.row,←v.before.eq j,c.hit]
    intro a ha
    rw [l.highRow (by omega : m≤a) (by omega),←v.before.eq j,c.above ha,l.zero]
  rw [←eq]
  exact (w.upper p).trans b'.desc.weak

end BM.Table
