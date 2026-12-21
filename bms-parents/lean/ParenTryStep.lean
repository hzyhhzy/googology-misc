import ParenTryReturn
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def trySkip (P : Table h) (x b m u : Nat) : Option (Table h) :=
  let p := P.prevWall b x
  if x<P.nextWall b x ∨ m<(P.take x).top then
    if P.guarded b m p then none else some (P.aim b m u p)
  else if P.p x 1=b then
    if P.guarded b m p then none else some (P.aim b m u x)
  else
    let t := P.land b m u
    if P.p b m<t then P.tryLanding x b m u t else none

def tryPatch (P : Table h) (x j b : Nat) : Option (Table h) :=
  if b<x ∧ P.guarded b 1 (P.prevWall b x) then none
  else some (P.patchGap x j b)

/-- Run one local rewrite without performing the initial separation pass. -/
def tryStep (P : Table h) : Option (Table h) :=
  let x := P.failure
  if (P.take x).Ordinary then P.tryProject x (P.take x)
  else if P.gapStart x=0 then
    let m := P.missRow x
    P.trySkip x (P.missed x m) m (P.p x m)
  else
    let j := P.gapStart x-1
    P.tryPatch x j (P.prevWall j x+1)

variable [R : Rank h]

theorem Skip.probe (w : Skip P x b m u) : Probe P (P.trySkip x b m u) := by
  have z := P.segment w.bx w.le
  unfold trySkip
  dsimp only
  have cap (ok : ¬P.guarded b m (P.prevWall b x)=true) :=
    (unguarded (Nat.lt_trans w.ux w.ub)).mp (Bool.eq_false_iff.mpr ok)
  split
  · rename_i hi
    split
    · trivial
    have d := w.aimed z (cap (by assumption))
    exact Advance.mk d.mq d.up.lex (w.high z d hi)
  rename_i low
  have ht : (P.take x).top=m := by have := w.top;omega
  have cut : P.nextWall b x=x := by have := z.le;omega
  rw [cut] at z
  split
  · split
    · trivial
    exact w.direct z ht (cap (by assumption)) (by assumption)
  rename_i ne
  have g := Nat.lt_of_le_of_ne (w.firstPath.next (Nat.ne_of_gt w.bx)).le (Ne.symm ne)
  split
  · have v : Landing P x b m u (P.land b m u) := ⟨w,ht,g,P.land_path _ _ _,by assumption⟩
    exact v.probe z
  trivial

theorem Crack.probe (w : Crack P x j b) : Probe P (P.tryPatch x j b) := by
  unfold tryPatch
  split
  · trivial
  rename_i ok
  have h : 0<b := by have := w.firstCut.1;omega
  obtain ⟨_,_,e⟩ := w.run fun l => (unguarded h).mp (Bool.eq_false_iff.mpr fun g => ok ⟨l,g⟩)
  exact e.correct

theorem Marked.probe (mp : P.Marked) (bad : ¬P.Standard) : Probe P P.tryStep := by
  have w := Focus.find mp bad
  unfold tryStep
  dsimp only
  split
  · exact w.tryProject (.refl _) (P.take_p (Nat.le_refl _) _) (by assumption) w.bad
  split
  · exact (Skip.find w (by assumption) (by assumption)).probe
  exact (Crack.find w (by assumption)).probe

end BM.Table
