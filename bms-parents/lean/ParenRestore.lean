import ParenDrift
import BMSeamSlide
/-!
Align two expansions at a seam. The inserted prefix may first
be replaced by a larger prefix with its own embedding.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {U V : Table h} {p q : Nat} {f : Nat → Nat}

theorem Live.later (l : P.Live) (mp : P.Marked) (hj : 0 < j) (k : Nat) :
    Slide (P.expand j) (P.expand (k+j)) P.n (k*P.w) P.top := by
  have he := l.root_w
  have hp := l.npos
  have hn := (l.lower_pre hj).le
  rw [l.lower_n] at hn
  have hw := P.expand_pre (by omega : j ≤ k+j)
  have hs : P.root+(k+1)*P.w = P.n+k*P.w := by rw [Nat.succ_mul];omega
  have size : (P.expand (k+j)).n = (P.expand j).n+k*P.w := by
    rw [l.expand_n,l.expand_n,Nat.add_mul];omega
  refine ⟨hp,hn,size,?_,?_,?_,?_⟩
  · intro i r h
    exact (hw.eq (by omega) _).symm
  · intro r hr
    rw [←hs,l.expand_head (by omega : k+1 ≤ k+j) hr,l.expand_seam hj,seam,
      if_neg (Nat.not_lt.mpr hr)]
  · intro r hr
    have c := l.head_path mp hr (by omega : 1 ≤ k+1) (by omega : k+1 ≤ k+j)
    rwa [hs,Nat.one_mul,he] at c
  intro i hi hv r
  have e := l.period (by omega : 1 ≤ k+1) (by omega : 0 < i-P.n)
    (by omega : P.root+(k+1)*P.w+(i-P.n) ≤ (P.expand (k+j)).n) r
  rw [hs,Nat.one_mul,he,show P.n+k*P.w+(i-P.n)=i+k*P.w by omega,
    show P.n+k*P.w-P.n=k*P.w by omega,Nat.add_sub_of_le (Nat.le_of_lt hi),←hw.eq hv] at e
  exact e

theorem Link.transfer (e : Link a h p q r (move a d x) y)
    (hp : p+1=a+d) (ht : t+1=a+k) (ha : a ≤ p) (hb : a ≤ q)
    (same : ∀ i, i ≤ a → f i = i) : retarget q t f y = move a k x := by
  rcases Nat.lt_or_ge x a with lo|ge
  · rw [move_lt lo] at e
    rw [move_lt lo,←(e.same (by omega)).1]
    rw [retarget_old (by omega : x ≤ q),same _ (by omega)]
  rw [move_ge ge] at e
  rw [move_ge ge,e.above ha (by omega),retarget_next (by omega)]
  omega

theorem Slide.extend_slot (w : Slide A V b d s) (z : Slide A Y b k s)
    (slot : Slot V U b h p q) (hp : p+1=b+d) (ht : t+1=b+k)
    (edge : ∀ r, 0 < r → r < s → V.p (p+1) r=b)
    (up : Emb (U.take q) (Y.take t) f) (same : ∀ i, i ≤ b → f i=i) :
    Emb U Y (retarget q t f) := by
  have hn := w.le
  have sz := slot.size
  have hv := w.len
  have hy := z.len
  have ha := slot.ge
  have hu : q < U.n := by omega
  have l := slot.left
  have g := slot.right
  have ty : (Y.take t).n=t := Nat.min_eq_left (by omega)
  have qu : (U.take q).n=q := Nat.min_eq_left ha
  refine ⟨by rw [retarget_old (Nat.zero_le _),up.zero],by rw [retarget_new hu];omega,?_,?_⟩
  · intro i j ij _
    have e := up.retarget_mono ha ij
    rw [ty] at e;exact e
  intro i hi r hr
  by_cases old : i ≤ q
  · rw [retarget_old old,retarget_old (Nat.le_trans (U.le _ _) old),←U.take_p old]
    exact (up.extend (Y.take_pre _)).hit (by omega) _
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ i)
  have hv' : 0 < v := by omega
  have c := slot.tail hv' hi r hr
  rw [retarget_next hv']
  by_cases one : v=1
  · subst v
    have lo : V.p (p+1) r ≤ b := by
      rcases Nat.lt_or_ge r s with lt|ge
      · rw [edge _ hr lt];exact Nat.le_refl _
      rw [hp,w.high ge];exact A.le _ _
    rw [←(c.same (by omega)).1,retarget_old (by omega),same _ lo,ht]
    rcases Nat.lt_or_ge r s with lt|ge
    · rw [edge _ hr lt];exact z.low lt
    rw [hp,w.high ge,←z.high ge];exact .one _ _ _
  have gt : b < b+(v-1) := by omega
  have le : b+(v-1) ≤ A.n := by omega
  rw [show p+v=b+(v-1)+d by omega,w.copy gt le] at c
  have tr := c.transfer hp ht l g same
  rw [tr,show t+v=b+(v-1)+k by omega,←z.copy gt le]
  exact .one _ _ _

end BM.Table
