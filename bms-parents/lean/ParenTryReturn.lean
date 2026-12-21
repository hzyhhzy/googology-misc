import ParenTryGate
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


set_option synthInstance.maxSize 256

/-- Bounded tests for a return when no private intervals were computed.
They inspect actual users of the relevant columns. -/
def returnReady (P : Table h) (x b m u t : Nat) : Bool := decide (
  (∀ y<x+1, ∀ s<h, P.child u x≤y ∧ t≤P.p y (s+1) → u≤P.p y (s+1)) ∧
  (∀ y<x, ∀ r<h, let a := P.p y (r+1)
    u<a ∧ P.p a m<u ∧ Chain P (m-1) x a ∧ P.child a x≤y → r+1≤m) ∧
  (P.p (P.child u x) (m+1)=u → t<u ∧
    (((List.range (P.n+1)).any fun y => decide (x<y ∧ u<P.p y 1 ∧ P.p y 1≤b))=true ∨ P.guarded u m x=true)))

theorem Landing.checked (w : Landing P x b m u t) (z : Segment P b x p x)
    (cap : Capped P b m x) (same : P.inheritAt b m t=P.take b)
    (st : (P.inheritAt x m b).Standard) (test : P.returnReady x b m u t=true) :
    ReturnCase P x b m u t := by
  unfold returnReady at test
  obtain ⟨quiet,ceil,after⟩ := of_decide_eq_true test
  refine ⟨w,same,st,?_,z.right.detached w.mp cap,?_,?_⟩
  · intro y s hy l hs e
    obtain _|s := s
    · omega
    have := w.positive
    have l := P.bound hs (by omega : P.p y (s+1)≠0)
    exact quiet y (by omega) s (by omega) ⟨hy,e⟩
  · intro a y r ua _ c l cy yx hr hit
    obtain _|r := r
    · omega
    have v := P.bound hr (by omega : P.p y (r+1)≠0)
    have k := ceil y yx r (by omega)
    dsimp only at k
    rw [hit] at k
    exact k ⟨ua,l,c,cy⟩
  intro hit
  obtain ⟨h,d|s⟩ := after hit
  · obtain ⟨y,n,b⟩ := List.any_eq_true.mp d
    have := List.mem_range.mp n
    obtain ⟨e,g,l⟩ := of_decide_eq_true b
    exact ⟨h,.inl ⟨y,1,e,by omega,Nat.one_pos,g,l⟩⟩
  exact ⟨h,.inr fun k => Bool.noConfusion (s.symm.trans ((unguarded w.ux).mpr k))⟩

def tryLanding (P : Table h) (x b m u t : Nat) : Option (Table h) :=
  if P.inheritAt b m t=P.take b then
    let Y := P.inheritAt x m b
    if Y.standardB then
      if P.guarded b m x=false ∧ P.returnReady x b m u t then some (P.returnStep x b m u t) else none
    else P.tryProject x Y
  else if P.guarded b m (P.prevWall b x) then none
  else some (P.stitch (P.inheritAt b m t) (P.prevWall b x))

theorem Landing.probe [R : Rank h] (w : Landing P x b m u t)
    (z : Segment P b x (P.prevWall b x) x) :
    Probe P (P.tryLanding x b m u t) := by
  have pos := Nat.lt_trans w.ux w.ub
  unfold tryLanding
  split
  · rename_i same
    dsimp only
    split
    · rename_i std
      split
      · rename_i ok
        exact (w.checked z ((unguarded pos).mp ok.1) same (standardB_iff.mp std) ok.2).progress
      trivial
    rename_i bad
    exact w.toFocus.tryProject (w.fall same) (w.lowerCrown.under w.row) w.lowerOrd
      (fun v => bad (standardB_iff.mpr v))
  rename_i diff
  split
  · trivial
  exact w.change z ((unguarded pos).mp (Bool.eq_false_iff.mpr (by assumption))) diff

end BM.Table
