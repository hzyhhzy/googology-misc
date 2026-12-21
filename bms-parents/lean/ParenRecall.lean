import ParenRiseFair
/-!
Locate the last generator for a return. If it ends at the
same position, the return is finished or the cut is internal.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def recall (P : Table h) (n t m : Nat) :=
  let V := P.capAt (P.launch n t m) m t
  (P.scan V V).2

structure Recall (P G : Table h) (n t m : Nat) : Prop extends Bloom P n t m P.n where
  log : LogEnd P G n t m

theorem Bloom.recall (w : Bloom P n t m P.n) : Recall P (P.recall n t m) n t m := by
  have f := w.launch_point
  exact ⟨w,f.fair.last w.toFair f.strict.lex
    (by rw [f.crown.n];exact f.up)
    (f.crown.earlier (by have := f.lo;have := w.before;omega)) _⟩

namespace Recall
theorem live (w : Recall P G n t m) : G.Live := w.log.live
theorem old (w : Recall P G n t m) (l : i<G.n) (r : Nat) : P.p i r=G.p i r :=
  w.log.diff.cols _ l _
theorem len (w : Recall P G n t m) : G.n ≤ P.n := w.log.short
theorem startG (w : Recall P G n t m) : n ≤ G.n := w.log.fair.start
theorem priorT (w : Recall P G n t m) : t<G.n := Nat.lt_of_lt_of_le w.before w.startG
theorem seam (w : Recall P G n t m) (le : G.top ≤ r) :
    P.p G.n r=P.p G.root r := by
  rw [w.old w.live.lt,w.log.pre.eq w.len,w.live.expand_seam
    (by have := w.lt;omega : 0 < P.n),Table.seam,if_neg (Nat.not_lt.mpr le)]

theorem floor (w : Recall P G n t m) (eq : G.n=P.n) : G.top ≤ m := by
  apply Nat.le_of_not_gt;intro lt
  have same : ∀ r, m ≤ r → r<G.top → G.p G.n r=G.p t r := by
    intro r a b
    rw [←w.log.diff.rows _ b,←w.old w.priorT,eq,w.tie r (by have := w.high;omega)]
  have h := w.high
  have pair : G.Pair (m-1) t G.n := by
    refine ⟨by have := w.height;omega,w.pos,w.priorT,Nat.le_refl _,?_,?_⟩
    · have p := w.path
      rw [←eq] at p
      exact p.same fun i _ hi => by
        rcases Nat.eq_or_lt_of_le hi with e|l
        · rw [e];exact (w.log.diff.rows _ (by omega)).symm
        exact (w.old l _).symm
    rw [Nat.sub_add_cancel w.crown.row,same _ (Nat.le_refl _) lt]
  have g := (w.log.fair.order w.startG (by unfold Inspect;omega) pair).lead G.top
    (by omega) (fun _ hi hj => same _ (by omega) hj)
  have z := w.seam (Nat.le_refl _)
  rw [eq,w.tie _ (by omega),w.old w.priorT,w.old w.live.lt] at z
  rw [←w.live.root_eq, z] at g
  exact Nat.not_le_of_lt (G.lt w.live.pos _) g

theorem equal (w : Recall P G n t m) (eq : G.n=P.n) (ht : G.top=m) :
    P.capAt P.n m t=G := by
  have v := w.log.fair.ord G.n (Nat.le_refl _) (m-1)
  have eg := w.live.root_eq
  rw [ht] at eg
  rw [Nat.sub_add_cancel w.crown.row,←eg] at v
  rw [←w.log.diff.rows _ (by have := w.high;omega : m-1<G.top),eq] at v
  have y := v.same (Q := P) (fun i _ hi => w.old
    (Nat.lt_of_le_of_lt hi (by rw [eq];exact P.lt (by have := w.lt;omega) _)) _)
  have z := w.seam (Nat.le_of_eq ht)
  rw [eq,w.cell] at z
  have e := w.near.unique_edge y w.pos w.live.pos z
  apply Table.ext (w.crown.n.trans eq.symm)
  intro i _ hi r _ _
  rw [w.crown.n] at hi
  rcases Nat.eq_or_lt_of_le hi with s|l
  · subst i
    rcases Nat.lt_trichotomy r m with lo|g|up
    · rw [w.crown.beforeRow lo,←eq];exact w.log.diff.rows _ (by omega)
    · rw [g,w.crown.hit,←eq,←ht,←w.live.root_eq,e]
    rw [w.crown.above up,←eq,top_zero (by omega : G.top<r)]
  rw [w.crown.prior l,w.old (by omega : i<G.n)]

theorem early (w : Recall P G n t m) (eq : G.n=P.n) (ht : G.top<m) : n ≤ G.root := by
  apply Nat.le_of_not_gt;intro lt
  have l := w.log.fair.root_le w.live lt
  have z := w.seam (by omega : G.top≤m-1)
  rw [eq] at z
  have c := (w.path.next (Nat.ne_of_gt w.lt)).le
  rw [z] at c
  have := P.lt w.live.pos (m-1);omega

end Recall
end BM.Table
