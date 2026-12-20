import BMSeamSlide
/-! Replace the embedded initial seam while retaining the copied suffix. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Emb.repair (up : Emb (P.expand k) Q f) (l : P.Live) (hk : 0 < k)
    (e : Emb P.lower Q g) (before : ∀ i, i < P.root → f i = g i)
    (last : f P.n = g P.n) :
    ∃ F, Emb (P.expand k) Q F ∧ ∀ i, i ≤ P.n → F i = g i := by
  let F := fun i => if i ≤ P.n then g i else f i
  have old : ∀ i, i ≤ P.n → F i = g i := fun _ hi => if_pos hi
  have new : ∀ i, P.n ≤ i → F i = f i := by
    intro i hi
    unfold F;split
    · rw [show i=P.n by omega,last]
    rfl
  have hp := l.longer hk
  refine ⟨F,⟨by rw [old _ (Nat.zero_le _),e.zero],by rw [new _ hp];exact up.bound,?_,?_⟩,old⟩
  · intro i j hi hv
    by_cases ht : j ≤ P.n
    · rw [old _ (by omega : i ≤ P.n),old _ ht]
      exact e.mono hi (by rw [l.lower_n];omega)
    rw [new _ (by omega : P.n ≤ j)]
    by_cases hs : P.n ≤ i
    · rw [new _ hs];exact up.mono hi hv
    rw [old _ (by omega : i ≤ P.n)]
    apply Nat.lt_trans _ (up.mono (by omega : P.n < j) hv)
    rw [last]
    exact e.mono (by omega) (by rw [l.lower_n];omega)
  intro i hi r hr
  by_cases hs : i ≤ P.n
  · have h : i ≤ P.lower.n := by rw [l.lower_n];omega
    rw [old _ hs,old _ (Nat.le_trans ((P.expand k).le _ _) hs),←(l.lower_pre hk).eq h]
    exact e.hit h r
  have hv : F ((P.expand k).p i r) = f ((P.expand k).p i r) := by
    rcases Nat.lt_or_ge ((P.expand k).p i r) P.n with lt|ge
    · rw [old _ (Nat.le_of_lt lt),before _ (l.referenced (by omega) hi lt)]
    exact new _ ge
  rw [new _ (by omega : P.n ≤ i),hv]
  exact up.hit hi r

theorem Mask.repair (w : Mask Y P s f) (hs : s < Y.top) (mp : P.Marked)
    (hk : 0 < k) (j : Nat) :
    ∃ F, Emb (Y.expand k) ((P.pump j).expand k) F ∧
      ∀ i, i ≤ Y.n → F i = (move P.n (j*P.w) ∘ f) i := by
  have ly : Y.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have l := w.live ly w.last
  have b := w.slide (l.slide_pump mp j) (.inl l.lt)
  obtain ⟨g,up,old⟩ := b.terms hs (mp.pump l j) k
  have after := (w.first hs mp).1.comp (l.seam_slide mp j).emb
  apply up.repair ly hk (after.extend ((l.pump j).lower_pre hk))
  · intro i hi
    have h1 := w.mono hi (Nat.le_of_lt ly.lt)
    rw [w.root hs] at h1
    rw [old _ (Nat.le_of_lt (Nat.lt_trans hi ly.lt)),Function.comp_apply,Function.comp_apply,
      move_lt h1,move_lt (Nat.lt_trans h1 l.lt)]
  rw [old _ (Nat.le_refl _),Function.comp_apply,Function.comp_apply,w.last,
    move_ge (Nat.le_of_lt l.lt),move_self]

end BM.Table
