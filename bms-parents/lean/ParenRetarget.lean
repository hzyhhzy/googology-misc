import ParenFairPath
/-!
Retarget direct edges in the appended part. The new target
can move to the right provided the old one is still accessible
along every row in which it is used.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def redirect (t u y : Nat) := if y=t then u else y

def repin (P : Table h) (n t u : Nat) :=
  build h P.n fun i r => if i<n then P.p i r else redirect t u (P.p i r)

@[simp] theorem repin_n (P : Table h) (n t u : Nat) :
    (P.repin n t u).n = P.n := rfl

@[simp] theorem repin_self (P : Table h) (n t : Nat) : P.repin n t t = P := by
  refine Table.ext rfl ?_
  intro i hi hu r hr hv
  change i ≤ P.n at hu
  have eq : (if i<n then P.p i r else redirect t t (P.p i r))=P.p i r := by
    unfold redirect;split
    · rfl
    split <;> omega
  rw [repin,build_p hu hr hv (by rw [eq];exact P.lt hi r),eq]

theorem repin_old (P : Table h) (t u : Nat) (hi : i<n) (r : Nat) :
    (P.repin n t u).p i r = P.p i r := by
  by_cases hi0 : i=0
  · rw [hi0,zero,zero]
  by_cases hr : r=0
  · rw [hr,base,base]
  by_cases hu : i ≤ P.n
  · by_cases hv : r ≤ h
    · rw [repin,build_p hu (by omega) hv (by rw [if_pos hi];exact P.lt (by omega) _),if_pos hi]
    rw [above _ (by omega : h < r),above _ (by omega : h < r)]
  rw [(P.repin n t u).outside (by rw [repin_n];omega : (P.repin n t u).n < i)
    (by omega),P.outside (by omega) (by omega)]

theorem repin_new (P : Table h) (ht : 0<t) (hn : u<n) (hi : n ≤ i) (hr : 0<r) :
    (P.repin n t u).p i r=redirect t u (P.p i r) := by
  have ne : redirect t u 0=0 := by unfold redirect;rw [if_neg (by omega)]
  by_cases hu : i ≤ P.n
  · by_cases hv : r ≤ h
    · rw [repin,build_p hu hr hv (by
        rw [if_neg (by omega : ¬i<n)]
        have := P.lt (by omega : 0 < i) r
        unfold redirect;split <;> omega),if_neg (by omega : ¬i<n)]
    rw [(P.repin n t u).above (by omega : h < r),P.above (by omega : h < r),ne]
  rw [(P.repin n t u).outside (by rw [repin_n];omega : (P.repin n t u).n < i) hr,
    P.outside (by omega) hr,ne]

theorem Pre.repin (d : Pre P Q) (ht : 0<t) (hn : u<n) :
    Pre (P.repin n t u) (Q.repin n t u) := by
  refine ⟨d.le,?_⟩
  intro i hi r
  rw [repin_n] at hi
  by_cases hr : r=0
  · rw [hr,base,base]
  rcases Nat.lt_or_ge i n with l|l
  · rw [P.repin_old _ _ l,Q.repin_old _ _ l,d.eq hi]
  rw [P.repin_new ht hn l (by omega),Q.repin_new ht hn l (by omega),d.eq hi]

structure Target (P : Table h) (n t m u : Nat) : Prop extends Band P n t m where
  lt : u<n
  route : Chain P m u t

namespace Target
theorem tu (w : Target P n t m u) : t≤u := w.route.le

theorem back (w : Target P n t m u) (hr : r ≤ m) :
    Chain (P.repin n t u) r u t :=
  (w.mp.mono (by have := w.start;have := w.lt;omega) w.route hr).same fun _ _ hi =>
    P.repin_old _ _ (Nat.lt_of_le_of_lt hi w.lt) _

theorem edge (w : Target P n t m u) (hi : i ≤ P.n) (r : Nat) :
    Chain (P.repin n t u) r i (P.p i r) := by
  apply Chain.step
  by_cases h : r=0
  · rw [h,base,base];exact .refl _
  rcases Nat.lt_or_ge i n with l|l
  · rw [P.repin_old _ _ l];exact .refl _
  rw [P.repin_new w.pos w.lt l (by omega),redirect]
  split
  · rename_i e
    rw [e]
    exact w.back ((w.outer l hi (by omega) (by rw [e];exact w.before)).limit
      (by rw [e];exact w.pos) e)
  exact .refl _

theorem chain (w : Target P n t m u) (hi : i ≤ P.n) (c : Chain P r i y) :
    Chain (P.repin n t u) r i y := by
  induction c with
  | refl => exact .refl _
  | step _ ih => exact (w.edge hi _).trans (ih (Nat.le_trans (P.le _ _) hi))

theorem forward (w : Target P n t m u) (hi : n ≤ i) (hu : i ≤ P.n)
    (c : Chain P r i t) : Chain (P.repin n t u) r i u := by
  by_cases hr : r=0
  · rw [hr];exact .base _ (by have := w.lt;omega)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have l := w.before
    have f := c.next (by omega)
    apply Chain.step
    rw [P.repin_new w.pos w.lt hi (by omega),redirect]
    split
    · exact .refl _
    rename_i ne
    have le : n ≤ P.p i r := by
      by_cases e : P.p i r < n
      · have := (w.outer hi hu (by omega) e).le
        have := f.le;omega
      omega
    exact ih _ (P.lt (by omega) _) le (Nat.le_trans (P.le _ _) hu) f

theorem mark (w : Target P n t m u) : (P.repin n t u).Marked := by
  intro i hi r
  rw [repin_n] at hi
  have c := w.mp i hi r
  have he := Nat.le_trans (P.le i r) hi
  rcases Nat.lt_or_ge i n with e|e
  · rw [P.repin_old _ _ e,P.repin_old _ _ e]
    exact w.chain he c
  rw [P.repin_new w.pos w.lt e (Nat.succ_pos _),redirect]
  split
  · rename_i eq
    exact (w.forward e hi (by rw [←eq];exact .step c)).next (by have := w.lt;omega)
  exact ((w.edge hi _).trans (w.chain he c)).next
    (Nat.ne_of_gt (P.lt (by have := w.before;omega) _))

end Target
end BM.Table
