import SCGTierCut

namespace SCG.Tower
noncomputable section
open F
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
namespace Tier

/-- All links into a new level have weight at least its previous
inner width. A direct entry at its first priority may use equality. -/
structure Incoming (k : Tier) (p w : ℕ) : Prop where
  low : k.prev ≤ w
  high : w < k.inner
  record : p = k.floor ∨ k.wire p ≤ w

theorem Incoming.push (k : Tier) (q n : ℕ) (a : F) :
    Incoming (k.push q n a) q k.inner :=
  ⟨le_rfl,k.more ..,Or.inl rfl⟩

theorem Incoming.of_cut (v : k.Valid) (l : q ≤ k.bound+1) :
    Incoming (k.cut q) q (k.width q) :=
  ⟨((k.cut q).wire_gt q).le,width_small v l,Or.inr le_rfl⟩

theorem Incoming.stay (a : Incoming k p w) (v : k.Valid) (l : q ≤ k.bound+1) (two : 2 ≤ q)
    (r : w ≤ k.width q) : k.cut q = k ∧ p ≤ q := by
  have e : k.cut q = k := by
    by_contra h
    exact (width_small v l).not_ge (((cut_prefix k q).strict h).trans (a.low.trans r))
  refine ⟨e,?_⟩
  rcases a.record with h|h
  · rw [h,← e]
    exact cut_floor _ two
  rw [width,e,wire] at r
  rw [wire] at h
  omega

theorem Incoming.preserve (a : Incoming k p w) (v : t.Valid) (l : q ≤ t.bound+1) (two : 2 ≤ q)
    (r : w ≤ t.width q) (y : Above p k t) :
    Above p k (t.cut q) ∧ p ≤ q := by
  induction y with
  | self =>
    obtain ⟨m,s⟩ := a.stay v l two r
    exact ⟨m.symm ▸ Above.self,s⟩
  | @more t x n c b o ih =>
    cases v with
    | push z _ m _ _ =>
      by_cases e : q < x
      · rw [width,cut,if_pos e] at r
        rw [cut,if_pos e]
        exact ih z (e.le.trans m) r
      rw [cut,if_neg e]
      exact ⟨b.more o,o.trans (le_of_not_gt e)⟩

theorem boundary_up (k t : Tier) (q n : ℕ) (a : F)
    (l : k.inner < t.inner) : Deep k t ↔ Deep k (t.push q n a) :=
  ⟨fun h => h.trans (Prefix.start ..),fun h => h.cut (Prefix.start ..) l⟩

theorem boundary_down (k : Tier) (v : t.Valid) (u : q ≤ t.bound+1)
    (l : k.inner < t.width q) : Deep k t ↔ Deep k (t.cut q) :=
  ⟨fun h => h.cut (cut_prefix ..) (l.trans (width_small v u)),
    fun h => h.trans (cut_prefix ..)⟩

#print axioms Incoming.preserve
end Tier

end
end SCG.Tower
