import SCGVisibility

namespace SCG.F
variable {p q j : ℕ} {i : Idx} {a b c t u x y : F}

def peak (p : ℕ) (a : F) : ℕ :=
  Nat.findGreatest (fun q => spine p q a.hdTop ≤ a) (p + a.count)

theorem base_spine (p : ℕ) (a : F) : spine p p a.hdTop ≤ a := by
  rw [spine_base]; exact high_le _ _

theorem peak_ge (p : ℕ) (a : F) : p ≤ peak p a :=
  Nat.le_findGreatest (Nat.le_add_right p _) (base_spine p a)

theorem peak_spec (p : ℕ) (a : F) : spine p (peak p a) a.hdTop ≤ a :=
  Nat.findGreatest_spec (P := fun q => spine p q a.hdTop ≤ a) (m := p) (Nat.le_add_right p a.count) (base_spine p a)

theorem peak_max (h : Box p a) (n : Physical a) (hp : 2 ≤ p) (l : p ≤ q)
    (s : spine p q a.hdTop ≤ a) : q ≤ peak p a :=
  Nat.le_findGreatest (on_spine l h n hp s).1 s

theorem peak_mono (hb : Box p b) (nb : Physical b) (hp : 2 ≤ p)
    (e : a.hdTop = b.hdTop) (l : a ≤ b) : peak p a ≤ peak p b := by
  apply peak_max hb nb hp (peak_ge p a)
  rw [← e]
  exact (peak_spec p a).trans l

theorem lt_of_peak_lt (ha : Box p a) (na : Physical a) (hp : 2 ≤ p)
    (e : a.hdTop = b.hdTop) (l : peak p a < peak p b) : a < b :=
  lt_of_not_ge (fun g => l.not_ge (peak_mono ha na hp e.symm g))

theorem peak_seen (h : Box p a) (n : Physical a) (hp : 2 ≤ p) :
    ∃ b, Walk ↑p (one ↑p a) ↑(peak p a) b ∧ b.hdTop = a.hdTop :=
  (on_spine (peak_ge p a) h n hp (peak_spec p a)).2

theorem Walk.whole (w : Walk ↑p (node ↑p a t) i b)
    (n : Physical (node ↑p a t)) :
    ∃ c, c ≤ a ∧ Box p c ∧ Physical c ∧ (i = ↑p ∧ b = c ∨ Walk ↑p c i b) := by
  obtain ⟨k,c,l,⟨m,h,u⟩,z⟩ :=
    w.exists_root (all_and.mpr ⟨n.under_of_le le_rfl,n.all⟩)
  obtain rfl := le_antisymm l (idx_le m)
  exact ⟨c,one_le_one.mp m,shape_coe.mp h,u,z⟩

theorem Walk.same_level (w : Walk ↑p (node ↑p a t) ↑p b)
    (n : Physical (node ↑p a t)) : b ≤ a := by
  obtain ⟨c,m,h,_,⟨_,rfl⟩|u⟩ := w.whole n
  · exact m
  exact (h.smaller u).le.trans m

theorem Walk.in_colour (w : Walk ↑p (node ↑p a t) ⊤ c)
    (n : Physical (node ↑p a t)) (v : Walk ↑p c ↑p b) : b < a := by
  obtain ⟨d,m,h,_,⟨e,_⟩|u⟩ := w.whole n
  · exact (WithTop.coe_ne_top e.symm).elim
  exact (h.smaller (u.trans v)).trans_le m

theorem Walk.spine_all (w : Walk ↑p (node ↑p a t) ↑q b)
    (n : Physical (node ↑p a t)) (hp : 2 ≤ p) : F.spine p q b.hdTop ≤ a := by
  obtain ⟨c,m,h,nc,⟨e,rfl⟩|u⟩ := w.whole n
  · obtain rfl : q = p := WithTop.coe_eq_coe.mp e
    exact (base_spine _ _).trans m
  exact (u.spine h nc hp).trans m

theorem Walk.header_all (w : Walk ↑p (node ↑p a t) ↑q b)
    (n : Physical (node ↑p a t)) (hp : 2 ≤ p) : b.hdTop ≤ a.hdTop :=
  (spine_header (hi_high ⊤ b) p q).symm.trans_le ((high_mono ⊤) (w.spine_all n hp))

theorem Walk.peak_bound (w : Walk ↑p (node ↑p a t) ↑q b)
    (n : Physical (node ↑p a t)) (hp : 2 ≤ p) (e : b.hdTop = a.hdTop) :
    q ≤ peak p a := by
  apply peak_max n.box n.args hp (WithTop.coe_le_coe.mp w.le)
  rw [← e]
  exact w.spine_all n hp

theorem Walk.ceiling (w : Walk i x ↑p a) (u : Ceiling j x)
    (e : a.hdTop = S) : p ≤ j := by
  have aux : ∀ {k b}, Walk i x k b → Ceiling j x →
      ∀ r : ℕ, k = ↑r → j < r → b.hdTop < S := by
    intro k b v
    clear w u
    induction v with
    | root _ => exact fun h => h.2.2
    | down _ _ ih => exact fun h => ih h.args
    | next _ ih => exact fun h => ih h.rest
  exact le_of_not_gt fun l => (aux w u _ rfl l).ne e

theorem special_peak (n : Physical (node ↑p a t)) (hp : 2 ≤ p)
    (c : Ceiling j (node ↑p a t)) (e : a.hdTop = S) : peak p a ≤ j := by
  obtain ⟨b,w,h⟩ := peak_seen n.box n.args hp
  exact w.ceiling (c.join le_rfl c.args ceiling_nil) (h.trans e)

#print axioms Walk.peak_bound
#print axioms lt_of_peak_lt
#print axioms special_peak

end SCG.F
