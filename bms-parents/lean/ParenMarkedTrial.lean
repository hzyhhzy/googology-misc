import ParenTryStep
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- If a higher reference blocks a local edit, try one separation
at the affected column, leaving all other columns for later. -/
def trySeparate (P : Table h) (a t : Nat) : Option (Table h) :=
  if 0<a ∧ 0<t ∧ t<P.incoming a then some (P.separate a t (P.fenceEnd a t)) else none

theorem trySeparate_ok [R : Rank h] (mp : P.Marked) (e : P.trySeparate a t=some Q) :
    Q.Marked ∧ P ≈ʳ Q := by
  unfold trySeparate at e
  split at e
  · rename_i b
    obtain rfl := Option.some.inj e
    have w := (Dock.find mp b.1 b.2.1 b.2.2).run
    exact ⟨w.marked,w.rank⟩
  contradiction

/-- A first-row crossing can sometimes be repaired without leaving
the separator in the result. Check that separating the proposed
answer produces exactly the certified raised table. -/
def fuseGap (P X : Table h) (b u y : Nat) : Table h :=
  let Q := P.aim b 1 u b
  if 0<b ∧ 1≤h ∧ X.p b 1<u ∧ u<b ∧ Chain X 1 u (X.p b 1) ∧
      b<y ∧ y≤X.n ∧ X.p y 1=u ∧ X.prevWall b y=b ∧ y<X.nextWall b y ∧
      X.guarded b 1 b=false ∧ (X.take b).standardB=true ∧
      1<Q.incoming b ∧ Q.Marked ∧
      Q.separate b 1 (Q.fenceEnd b 1)=X.aim b 1 u b
  then Q else X

theorem fuseGap_ok [R : Rank h] (mx : X.Marked) (same : P ≈ʳ X) :
    (P.fuseGap X b u y).Marked ∧ P ≈ʳ P.fuseGap X b u y := by
  unfold fuseGap
  dsimp only
  split
  · rename_i ok
    obtain ⟨hb,hh,lo,ub,c,l,n,hit,cut,high,guard,std,v,mq,e⟩ := ok
    have z := X.segment l n
    rw [cut] at z
    have d := (z.left.detached mx ((unguarded hb).mp guard)).aimed mx lo ub Nat.one_pos hh
      (.base X (by omega)) c
    have low := d.lower (standardB_iff.mp std)
    have up := d.upper (Stored.span z.twig mx (Nat.le_of_lt l) high)
      (by intro r hr;rw [show r=0 by omega,take_n,Nat.min_eq_left n];exact .base _ (by omega))
      (by rw [take_n,Nat.min_eq_left n,←hit,←X.take_p (Nat.le_refl y) 1];exact .one _ _ _)
    have eq := (Dock.find mq hb Nat.one_pos v).run.rank
    rw [e] at eq
    exact ⟨mq,same.trans ((show X ≈ʳ X.aim b 1 u b from ⟨low,up⟩).trans eq.symm)⟩
  exact ⟨mx,same⟩

def trialSplit (P : Table h) (a t : Nat) :=
  (P.trySeparate a t).map fun X =>
    if t=1 then P.fuseGap X a (P.p P.failure 1) (P.failure+1) else X

def trialFence (P : Table h) :=
  let x := P.failure
  let target :=
    match P.opening x with
    | .inr Y => (Y.maker.root,Y.maker.top)
    | .inl _ =>
      if P.gapStart x=0 then (P.missed x (P.missRow x),P.missRow x)
      else (P.prevWall (P.gapStart x-1) x+1,1)
  P.trialSplit target.1 target.2

theorem trialSplit_ok [R : Rank h] (mp : P.Marked) (e : P.trialSplit a t=some Q) :
    Q.Marked ∧ P ≈ʳ Q := by
  obtain ⟨X,s,h⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨mx,k⟩ := trySeparate_ok mp s
  rw [←h]
  split
  · exact fuseGap_ok mx k
  exact ⟨mx,k⟩

/-- Between separations every trial step increases lexicographic order.
Remembering just the inputs to separations suffices to break cycles. -/
def trialMove (P : Table h) (seen : List (Table h)) :=
  match P.tryStep with
  | some Q => some (Q,seen)
  | none => if seen.any P.same then none else P.trialFence.map fun Q => (Q,P::seen)

theorem trialMove_ok [R : Rank h] {seen next : List (Table h)} (mp : P.Marked)
    (bad : ¬P.Standard) (e : P.trialMove seen=some (Q,next)) :
    Q.Marked ∧ P ≈ʳ Q := by
  unfold trialMove at e
  split at e
  · rename_i X d
    have eq := (Prod.mk.inj (Option.some.inj e)).1
    subst Q
    have v := mp.probe bad
    rw [d] at v
    have a : Advance P X := v
    exact ⟨a.mark,a.rank⟩
  split at e
  · contradiction
  obtain ⟨Y,g,l⟩ := Option.map_eq_some_iff.mp e
  have eq := (Prod.mk.inj l).1
  subst Q
  unfold trialFence at g
  exact trialSplit_ok mp g

/-- A bounded attempt can switch to the ordinary converter once the
whole table passes its stricter input test. No unverified iterate
is ever returned as a completed answer. -/
def markedTrialAux (r : Nonempty (Rank h)) : Nat → List (Table h) → Table h → Option (Table h)
  | 0, _, _ => none
  | k+1, seen, P =>
    if o : P.Ordinary then some (normalizeWith r P o .auto)
    else
      match P.trialMove seen with
      | none => none
      | some (Q,next) => markedTrialAux r k next Q

def markedTrial (r : Nonempty (Rank h)) (k : Nat) (P : Table h) :=
  markedTrialAux r k [] P

theorem markedTrialAux_correct [R : Rank h] (r : Nonempty (Rank h)) {seen : List (Table h)}
    (mp : P.Marked) (v : markedTrialAux r k seen P=some Q) : Normal P Q := by
  induction k generalizing P seen with
  | zero => simp [markedTrialAux] at v
  | succ k ih =>
    rw [markedTrialAux] at v
    split at v
    · rename_i o
      obtain rfl := Option.some.inj v
      exact normalizeWith_correct r o .auto
    rename_i no
    split at v
    · contradiction
    rename_i X next e
    obtain ⟨m,a⟩ := trialMove_ok mp (fun s => no s.ordinary) e
    have z := ih m v
    exact ⟨z.std,a.trans z.eq⟩

theorem markedTrial_correct [R : Rank h] (r : Nonempty (Rank h))
    (mp : P.Marked) (v : markedTrial r k P=some Q) : Normal P Q :=
  markedTrialAux_correct r (seen := []) mp v

end BM.Table
