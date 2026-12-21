import ParenReturnCase
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- The short or long replacement at a weak return. A high first
child forces the long choice without comparing the other pieces. -/
def returnAt (P : Table h) (m t u i : Nat) :=
  let d := P.child i P.n
  let z := P.piece m u i P.n d
  if P.p (P.child u P.n) (m+1)=u then
    P.prolong m t u d z.1 z.2 (P.capAt i m u)
  else P.decideAt m t u i d z.1 z.2 (P.elect m t u i)

def returnStep (X : Table h) (x i m u t : Nat) :=
  X.stitch ((X.inheritAt x m i).returnAt m t u i) x

theorem Replacement.diff (v : Replacement P A m u i) (w : Context P X m t u i) :
    Diff X (X.stitch A P.n) i m := by
  have c := w.live
  have z := v.before.trans (X.stitch_pre A P.n)
  have e := w.change v
  refine ⟨Nat.lt_trans w.up w.ui,Nat.le_trans e.left e.le,Nat.le_trans e.right e.ge,
    fun _ l => e.past l,fun _ h => e.same (Nat.le_refl _) h,?_⟩
  rw [←z.eq (Nat.le_of_eq c.n.symm),c.hit,w.eq w.lastLt]
  exact w.pt.2.2

variable [R : Rank h]
namespace ReturnCase
variable (w : ReturnCase X x i m u t)
include w

omit R in
theorem lastLeg :
    let P := X.inheritAt x m i
    Leg P m t u i P.n (P.child i P.n) := by
  have q := w.route0.previous w.route0.last w.route0.length
  rw [w.previousAt] at q
  exact w.leg q w.ub

theorem resolve :
    let P := X.inheritAt x m i
    let A := P.returnAt m t u i
    Replacement P A m u i ∧ X ≈ʳ X.stitch A P.n := by
  have q := w.lastLeg
  have p := q.piece
  dsimp only [returnAt]
  split
  · rename_i h
    rw [w.weakChild,w.lowerCrown.old (Nat.lt_of_le_of_lt w.childBefore w.bx)] at h
    obtain ⟨tu,v⟩ := w.highUse h
    rw [←w.lowerCrown.size] at v
    refine ⟨p.replacement w.ub,?_⟩
    by_cases l : UsesAfter X u i (X.inheritAt x m i).n
    · exact (p.deepRank w.context tu (by rw [w.weakChild,w.lowerCrown.old
        (Nat.lt_of_le_of_lt w.childBefore w.bx)];exact h) l).1
    exact (p.sealedRank w.context tu l (v.resolve_left l)).1
  rename_i h
  rw [w.weakChild,w.lowerCrown.old (Nat.lt_of_le_of_lt w.childBefore w.bx)] at h
  exact ⟨p.decision w.ub _,p.contextRank w.context ((w.track h).elect p.src)⟩

theorem progress : Advance X (X.returnStep x i m u t) := by
  have q := w.resolve
  unfold returnStep
  have a := w.context.marked q.1
  have b := q.1.diff w.context
  have c := q.2
  rw [w.lowerCrown.size] at a b c
  exact ⟨a,b.lex,c⟩

end ReturnCase

end BM.Table
