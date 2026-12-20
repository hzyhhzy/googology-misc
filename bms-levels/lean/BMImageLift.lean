import BMImage
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y : Table h}
  {f g : Nat → Nat}

def movedMap (a d : Nat) (f : Nat → Nat) (x : Nat) :=
  if x < a+d then x else f (x-d)+d

theorem moved_low (hi : i < a+d) (f : Nat → Nat) :
    movedMap a d f i = i := if_pos hi

theorem moved_high (hi : a ≤ i) (d : Nat) (f : Nat → Nat) :
    movedMap a d f (i+d) = f i+d := by
  rw [movedMap,if_neg (by omega : ¬i+d < a+d),Nat.add_sub_cancel]

theorem Slide.row (w : Slide P U u d m) (hi : u ≤ i) (hi' : i ≤ P.n)
    (e : i = u → m ≤ r) : U.p (i+d) r = move u d (P.p i r) := by
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    rw [w.high (e rfl),move_lt (P.lt w.pos _)]
  exact w.copy lt hi' _

namespace Image

theorem moved (w : Image P Q a s f) (hu : u ≤ a) (hi : i ≤ P.n) :
    movedMap a d f (move u d i) = move u d (f i) := by
  by_cases e : i < a
  · rw [w.old e,moved_low (by have := move_high u d i;omega : move u d i < a+d)]
  have := w.tall hi
  rw [move_ge (by omega : u ≤ i),moved_high (by omega : a ≤ i),move_ge (by omega : u ≤ f i)]

theorem raised (w : Image P Q a s f)
    (lp : Slide P U u d m) (lq : Slide Q V u d m)
    (safe : Safe a s m u) (slot : Slot U V (a+d) s p q) :
    Image U V (a+d) s (movedMap a d f) := by
  have hu := safe.le
  have hu0 := lp.pos
  have hw := w.pos
  have le := w.anchor
  have len := lp.len
  have hit : ∀ ⦃r⦄, r < s → Chain V r (movedMap a d f (a+d)) (a+d) := by
    intro r hr
    have c := lq.emb.path (w.size le) (w.touch hr)
    rw [←w.moved hu le,move_ge hu] at c;exact c
  refine ⟨by omega,by omega,by rw [lp.len,lq.len,moved_high le,w.last],
    ?_,fun _ hi => moved_low hi _,hit,?_⟩
  · intro i j hij hj
    by_cases early : j < a+d
    · rw [moved_low early,moved_low (by omega : i < a+d)];exact hij
    let z := j-d
    have hz : j=z+d := by unfold z;omega
    rw [hz,moved_high (by omega : a ≤ z)]
    by_cases old : i < a+d
    · rw [moved_low old];have := w.tall (by omega : z ≤ P.n);omega
    let y := i-d
    have hy : i=y+d := by unfold y;omega
    rw [hy,moved_high (by omega : a ≤ y)]
    exact Nat.add_lt_add_right (w.mono (by omega : y < z) (by omega)) _
  intro j r hj hr
  by_cases old : j < a+d
  · left
    rw [moved_low old,moved_low (Nat.lt_of_le_of_lt (U.le _ _) old),slot.fixed (.inl old)]
    exact .one _ _ _
  by_cases anchor : j = a+d ∧ r < m ∧ u = a
  · obtain ⟨rfl,h1,rfl⟩ := anchor
    have he : r < s := Nat.lt_of_lt_of_le h1 (safe.limit hu0 rfl)
    left
    rw [moved_low (U.lt (by omega : 0 < u+d) _),slot.fixed (.of_le
      (Nat.le_refl _) (Nat.le_of_lt he))]
    exact (hit he).trans (.one _ _ _)
  let i := j-d
  have hi : j = i+d := by unfold i;omega
  have h1 : a ≤ i := by omega
  have h2 : i ≤ P.n := by omega
  rw [hi,lp.row (by omega : u ≤ i) h2 (by omega),w.moved hu (Nat.le_trans (P.le _ _) h2),
    ←move_ge (Nat.le_trans hu h1) d,w.moved hu h2]
  rcases w.edge h2 hr with c|⟨last,top,low,eq,c⟩
  · exact .inl (lq.emb.path (w.size h2) c)
  have h := P.lt (by omega : 0 < i) r
  have nt : u < P.n := by omega
  have path := lq.emb.path (w.size h2) c
  rw [move_ge hu] at path
  exact .inr ⟨by rw [lp.len,move_ge (Nat.le_trans hu h1),last],
    by rw [lp.rebase.top_eq nt];exact top,low,by rw [eq,move_ge hu],path⟩

end Image

def imageRule : Rule h := fun P Q a s _ _ g => g = 0 ∧ ∃ f, Image P Q a s f

theorem image_lifts : Lifts (imageRule (h := h)) := by
  intro P Q U V a s p q z u d m _ _ _ _ data safe _ _ lp lq slot _ _
  obtain ⟨rfl,_,w⟩ := data
  exact ⟨rfl,_,w.raised lp lq safe slot⟩

variable [R : Rank h]

theorem image_bound : BaseBound (imageRule (h := h)) := by
  rintro P Q a s p q z _ _ mq _ ⟨_,_,w⟩
  exact w.rank mq

theorem Slot.image (slot : Slot P Q a s p q) (mp : P.Marked) (mq : Q.Marked)
    (w : Image (P.take p) (Q.take q) a s f) : P ≼ʳ Q :=
  Guard.rank (W := imageRule) (g := 0) ⟨slot,mp,mq,slot.ge,rfl,_,w⟩ image_lifts image_bound

end BM.Table
