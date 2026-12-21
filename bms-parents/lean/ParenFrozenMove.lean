import ParenFrozen
/-!
Two possible positions of the earlier endpoint when
a truncated new copy is compared with the frozen prefix.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Fair.frozenAligned (w : Fair P n t m) (v : Pre Q (P.expand k))
    (cap : Q.n+t<n+n) (d : P.Aligned a b i k) (out : P.root<n) (idx : 0<i)
    (e : Q.Pair r (move P.root (i*P.w) a) (b+i*P.w)) :
    Q.InOrder r (move P.root (i*P.w) a) (b+i*P.w) := by
  have hl := d.live
  have ha := d.lt
  have hb := d.last
  have hi := d.index
  have old : move P.root (i*P.w) b = b+i*P.w := by
    rcases d.block with h|h
    · exact move_ge h _
    simp [h]
  have pos : 0 < a := by
    by_cases ha0 : a = 0
    · have f := e.pos
      rw [ha0,move_lt hl.pos] at f
      omega
    omega
  have hc := hl.pull w.mp hi hb (r := r) (a := a) (by rw [old]; exact (e.pre v).path)
  apply w.oldMirror v cap d out idx e pos hc _ _ (fun x => x)
  · intro s hs
    apply hl.or_old hi (by omega)
    intro h h'
    subst a
    obtain _|j := i
    · contradiction
    by_cases m : r+1 < P.top
    · have f := (e.pre v).eq
      rw [move_self,hl.expand_copy ha hb hi] at f
      have u := hl.head_low w.mp hi m
      have l := (P.expand k).lt (by have := hl.pos; omega : 0 < P.root+(j+1)*P.w) (r+1)
      unfold move at f
      split at f <;> omega
    omega
  intro s hs
  rw [← old]
  apply hl.or_old hi hb
  intro h h'
  subst b
  obtain _|j := i
  · contradiction
  by_cases m : r+1 < P.top
  · have f := (e.pre v).eq
    rw [move_lt ha,expand_old (by omega : a < P.n)] at f
    have u := hl.head_low w.mp hi m
    have l := P.lt pos (r+1)
    omega
  omega


theorem Fair.frozenHead (w : Fair P n t m) (v : Pre Q (P.expand k))
    (cap : Q.n+t<n+n) (hl : P.Live) (old : P.root<n) (hj : j ≤ k)
    (pos : 0<j) (hb : P.root ≤ b) (hb' : b<P.n) (e : Q.Pair r P.root (b+j*P.w)) :
    Q.InOrder r P.root (b+j*P.w) := by
  have eq : P.root+0*P.w=P.root := by simp
  have p : (P.expand k).Pair r (P.root+0*P.w) (b+j*P.w) := by rw [eq];exact e.pre v
  rcases Nat.eq_or_lt_of_le hb with he|lt
  · subst b
    have up : P.top ≤ r+1 := by
      by_cases hr : r+1 < P.top
      · obtain _|d := j
        · contradiction
        have f := (e.pre v).eq
        rw [expand_old hl.lt] at f
        have := P.lt hl.pos (r+1)
        have := hl.head_low w.mp hj hr
        omega
      omega
    have z := hl.head_pair pos hj up
    rw [eq] at z
    exact z.pre v (Nat.le_of_lt e.lt) e.le
  have c := (hl.across w.mp pos hj (Nat.le_refl _) hl.lt hb hb' p.path).2.1
  apply w.oldMirror v cap ⟨hl,lt,hb',hj,.inl hb⟩ old pos e hl.pos c
  · intro s _;rw [expand_old hl.lt,move_lt (P.lt hl.pos _)]
  · intro s _;exact hl.expand_copy lt hb' hj _
  intro z
  rw [move_self] at z
  apply z.shift (by omega) (by omega)
  intro u hu hu' s _
  have e0 := Nat.le_trans hu' v.le
  rw [v.eq (by omega : P.root+j*P.w+u ≤ Q.n),v.eq (by omega : P.root+u ≤ Q.n)]
  have f := hl.period (k := k) (i := 0) (j := j) (by omega) hu (by omega) s
  rwa [eq] at f

end BM.Table
