import BMColors
/-! No new label can be a subset of an earlier label. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q n : Nat}
  {P Q U V A B C G X Y Z O : Table h}
  {c : Nat → Nat} {F H J : Nat → Prop} {L : Nat → Nat → Prop}
variable {c' : Nat → Nat} {L' : Nat → Nat → Prop}


namespace ColorStep

theorem copy_distinct (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : i < j) (ha : a < j) (hj : j ≤ q) :
    ¬Sub (L' j) (L' i) := by
  intro inc
  have o := w.pastLabels
  obtain ⟨_,ea,lo,hx⟩ := w.mid ha hj
  have n := Nat.le_trans hx w.beginX.le
  obtain ⟨hv,_,new,_⟩ := w.subs ha hj
  rw [(w.copy ha hj).2] at inc
  rcases Nat.lt_trichotomy i a with early|eq|mid
  · apply o.distinct early (Nat.le_trans w.slot.left w.slot.le)
    rw [ea] at early
    have k := w.keep (by omega : i ≤ a)
    rw [←k.2,ea]
    rw [(w.copy ha hj).2] at new
    exact new.trans inc
  · apply o.distinct (by omega : G.root+d*G.w < j+d*G.w) n
    rw [eq,(w.keep (Nat.le_refl _)).2,ea] at inc
    intro t bit
    by_cases f : L (G.root+d*G.w) t
    · exact f
    exact hv (inc ⟨bit,fun b => False.elim (f b)⟩)
  apply o.distinct (by omega : i+d*G.w < j+d*G.w) n
  obtain ⟨_,ov,_,prev⟩ := w.subs mid (by omega)
  intro t bit
  by_cases f : L (G.root+d*G.w) t
  · exact ov f
  exact prev (inc ⟨bit,fun b => False.elim (f b)⟩)

theorem distinct (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : i < j) (hj : j ≤ Q.n) : ¬Sub (L' j) (L' i) := by
  have o := w.pastLabels
  have hp := w.slot.left
  have le := w.slot.le
  have size := w.slot.size
  rcases Nat.lt_or_ge a j with ha|prev
  · rcases Nat.lt_or_ge q j with tail|inside
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt tail)
      have du : 0 < u := by omega
      rcases Nat.lt_or_ge a i with late|early
      · rcases Nat.lt_or_ge q i with also|bridge
        · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt also)
          rw [(w.shift du).2,(w.shift (by omega : 0 < v)).2]
          exact o.distinct (by omega) (by omega)
        exact w.bridge late bridge du hj
      rw [(w.shift du).2,(w.keep early).2]
      exact o.distinct (by omega) (by omega)
    exact w.copy_distinct hi ha inside
  rw [(w.keep prev).2,(w.keep (by omega : i ≤ a)).2]
  exact o.distinct hi (by omega)

theorem labels (w : ColorStep O P Q X Z C G d a s p q c L c' L') : Labels O Q c' L' :=
  ⟨(w.keep (Nat.zero_le _)).1.trans w.pastLabels.zero,
    fun _ h => w.valid h,fun _ h h' => w.parent h h',fun _ _ h h' => w.distinct h h'⟩

end ColorStep

theorem Edit.labels (w : Edit P Q X Z C G d a s p q) (old : Labels O P c L) :
    ∃ c' L', Labels O Q c' L' := by
  obtain ⟨c',L',v⟩ := w.coloring old
  exact ⟨c',L',v.labels⟩

end BM.Table
