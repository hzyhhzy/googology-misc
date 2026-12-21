import ParenPieceTrail
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- Follow an ancestor path inside the intact part of a round. -/
theorem RoundFrame.follow (w : RoundFrame P Q V m t u k α i j d l f)
    (xl : x≤l) (_hr : 0<r) (low : x=l → r<m) (path : Chain P r x y) :
    Chain V r (f x) (f y) := by
  have a := w.chart.path (Nat.le_trans xl w.stop.2.1.le) path
  have b := w.chart.shift w.al
  have h : f x≤l+k := by rw [←b];exact w.chart.weak xl w.stop.2.1.le
  have e : f x=l+k → r<m := by
    intro eq
    apply low;apply Nat.le_antisymm xl;apply Nat.le_of_not_gt;intro lt
    have := w.chart.mono lt w.stop.2.1.le;omega
  exact a.same fun _ _ hx => w.read (by omega)

/-- A transported occurrence may have an arbitrarily enlarged prefix.
Only addresses up to u have to use the original chart. -/
theorem RoundFrame.moveTrail (w : RoundFrame P Q V m t u k α i j d l f)
    (v : Trail X P u i p d c s g)
    (free : Detached X u m p)
    {F : Nat → Nat} (e : Rebase X Y p q F) (same : ∀ x, x≤u → F x=f x)
    (cj : c≤j) (sm : s≤m) :
    ∃ G, Trail Y V (f u) (f i) q (d+k) (c+k) s G := by
  have l0 := e.length
  have b := v.wide
  have a := free.base
  have lo := e.old a
  rw [same _ (Nat.le_refl _)] at lo
  let H := fun x => if x=f u then f i else x
  let G := combo p q H (f ∘ g)
  have ne : ∀ ⦃x⦄, q<x → G x=f (g (p+(x-q))) := by
    intro x hx;unfold G combo;rw [if_neg (by omega)];rfl
  have eq : ∀ ⦃x⦄, x≤X.n → (x≤p → x≤u) → G (F x)=f (g x) := by
    intro x hx hu
    by_cases px : x≤p
    · have ux := hu px
      unfold G;rw [combo_old (e.old px),same x ux]
      unfold H
      rcases Nat.eq_or_lt_of_le ux with rfl|l'
      · rw [if_pos rfl,v.anchor]
      rw [if_neg (Nat.ne_of_lt (w.chart.mono l' (Nat.le_of_lt w.length))),v.old _ l']
    rw [e.place (by omega) hx,ne (by omega : q<q+(x-p)),Nat.add_sub_cancel_left,
      Nat.add_sub_of_le (by omega : p≤x)]
  have ad := w.freeAt
  have sh : ∀ ⦃x⦄, p<x → x≤X.n → f (g x)=g x+k :=
    fun _ h h' => w.chart.shift (by have := v.start h h';omega)
  refine ⟨G,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro x hx;unfold G H;rw [combo_old (by omega : x≤q),if_neg (by omega)]
  · unfold G H;rw [combo_old lo,if_pos rfl]
  · intro x hx h;rw [ne hx,sh (by omega : p<p+(x-q)) (by omega)]
    exact Nat.add_le_add_right (v.start (by omega) (by omega)) _
  · rw [←e.last b,eq (Nat.le_refl _) (by omega),sh b (Nat.le_refl _),v.last]
  · intro x y hx hy hu
    rw [ne hx,ne (by omega : q<y),sh (by omega : p<p+(x-q)) (by omega),
      sh (by omega : p<p+(y-q)) (by omega)]
    exact Nat.add_lt_add_right (v.mono (by omega) (by omega) (by omega)) _
  intro x r hx hu hr hs
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hx)
  have qz : 0<z := by omega
  have x0 : p<p+z := by omega
  have x1 : p+z≤X.n := by omega
  have h := v.path x0 x1 hr (by omega)
  rw [e.row qz x1 hr,eq (Nat.le_trans (X.le _ _) x1) (fun h => (free.safe x0 x1 hr h).le),
    ←e.index qz x1,eq x1 (by omega)]
  have b0 := v.stop x0 x1
  have b1 := w.later
  apply w.follow (by omega) hr _ h
  intro gl
  rcases Nat.eq_or_lt_of_le x1 with h|h
  · omega
  have := v.mono x0 h (Nat.le_refl _);rw [v.last] at this;omega

end BM.Table
