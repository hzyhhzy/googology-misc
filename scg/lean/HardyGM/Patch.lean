import HardyGM.Atlas

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

local notation "𝕀" => unitInterval
variable {X : Type} [TopologicalSpace X] {f : Fin 2 → ℂ → X}
  {m : ℕ} {i j : Fin 2} {x y : ℂ}

abbrev Mesh (m : ℕ) (c : ℂ) (L H : Set (Set ℂ)) :=
  Slice disk (tips m) (marks m 0) (paths m) c L H
variable {c : ℂ} {L H : Set (Set ℂ)} {e e' : Set ℂ}

abbrev nodes (m : ℕ) (c : ℂ) := insert c (tips m)
abbrev edges (m : ℕ) (L : Set (Set ℂ)) := paths m ∪ L

def twice {I Y : Type} (g : Fin 2 → I → Y) (U : Set I) : Set Y := g 0 '' U ∪ g 1 '' U

theorem mem_twice {I Y : Type} {g : Fin 2 → I → Y} {U : Set I} {p : Y} :
    p ∈ twice g U ↔ ∃ i, ∃ u ∈ U, g i u = p := by
  constructor
  · rintro (h|h)
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  rintro ⟨i,h⟩
  fin_cases i
  · exact Or.inl h
  exact Or.inr h

theorem twice_small {I Y : Type} (g : Fin 2 → I → Y) {U : Set I} (h : U.Finite) :
    (twice g U).Finite ∧ (twice g U).ncard ≤ 2*U.ncard := by
  refine ⟨(h.image _).union (h.image _),?_⟩
  rw [twice,two_mul]
  exact (ncard_union_le _ _).trans (Nat.add_le_add (ncard_image_le h) (ncard_image_le h))

abbrev liftSets (f : Fin 2 → ℂ → X) (i : Fin 2) (U : Set ℂ) := f i '' U

namespace Charts
variable (a : Charts m f)
include a

theorem outside (h : x ∈ disk) (u : x ∉ marks m 0) (r : y ∈ disk)
    (eq : f i x = f i y) : x = y := by
  by_cases p : x ∈ discBd disk
  · obtain ⟨b,t,rfl⟩ := walk_full a.pos p
    have k : t ≠ 0 := by rintro rfl; exact u ⟨b,rfl⟩
    exact ((a.edge i i b t y k r eq).resolve_right (fun w => w.1 rfl)).2
  exact (a.locked i i x y ⟨h,p⟩ r eq).2

theorem faithful (h : e ⊆ disk) (u : (e ∩ marks m 0).Subsingleton) (i : Fin 2) :
    InjOn (f i) e := by
  intro x hx y hy eq
  by_cases p : x ∈ marks m 0
  · by_cases q : y ∈ marks m 0
    · exact u ⟨hx,p⟩ ⟨hy,q⟩
    exact (a.outside (h hy) q (h hx) eq.symm).symm
  exact a.outside (h hx) p (h hy) eq

theorem match_side {b : Fin m × Bool} {t : 𝕀} (n : t ≠ 0) (q : y ∈ disk)
    (eq : f i (walk b t) = f j y) : ∃ b' : Fin m × Bool, walk b' t = y ∧
      f i '' range (walk b) = f j '' range (walk b') := by
  rcases a.edge i j b t y n q eq with ⟨rfl,h⟩|⟨_,d,l,h⟩
  · exact ⟨b,h,rfl⟩
  refine ⟨d,l,?_⟩
  rw [←range_comp,←range_comp]
  exact congrArg range (funext h)

variable (s : Mesh m c L H)
include s

theorem edge_inj (p : e ∈ edges m L) (i : Fin 2) : InjOn (f i) e :=
  a.faithful (s.lines p) (s.unique e p) i

theorem point (i : Fin 2) (p : x ∈ disk) : f i x ∈ twice f (nodes m c) ↔ x ∈ nodes m c := by
  refine ⟨?_,fun q => mem_twice.mpr ⟨i,x,q,rfl⟩⟩
  intro v
  obtain ⟨j,y,q,eq⟩ := mem_twice.mp v
  by_cases h : x ∈ discBd disk
  · obtain ⟨b,t,rfl⟩ := walk_full a.pos h
    by_cases n : t = 0
    · exact Or.inr (n ▸ corner b)
    obtain ⟨d,rfl,_⟩ := a.match_side n (s.points q) eq.symm
    rcases q with l|l
    · have r : walk d t ∈ discBd disk := disk_bd.mpr (walk_norm ..)
      exact (s.inner.2 (l ▸ r)).elim
    rcases walk_tip l with rfl|rfl
    · exact Or.inr (corner _)
    exact Or.inr (middle _)
  exact (a.locked i j x y ⟨p,h⟩ (s.points q) eq.symm).2.symm ▸ q

theorem merge {i j : Fin 2} (u : e ∈ edges m L) (v : e' ∈ edges m L)
    (hx : x ∈ e) (hy : y ∈ e') (k : f i x = f j y) (q : x ∉ nodes m c) :
    f i '' e = f j '' e' := by
  have z : y ∉ nodes m c := by
    intro h
    exact q ((a.point s i (s.lines u hx)).mp (k.symm ▸ mem_twice.mpr ⟨j,y,h,rfl⟩))
  rcases u with ⟨b,rfl⟩|u
  · obtain ⟨t,rfl⟩ := hx
    have n : t ≠ 0 := by rintro rfl; exact q (Or.inr (corner b))
    obtain ⟨d,rfl,g⟩ := a.match_side n (s.lines v hy) k
    have p : range (walk d) ∈ paths m := ⟨d,rfl⟩
    by_cases e0 : range (walk d) = e'
    · exact e0 ▸ g
    exact (z (s.graph.disj _ (Or.inl p) _ v e0 ⟨⟨t,rfl⟩,hy⟩)).elim
  obtain ⟨rfl,rfl⟩ := a.locked i j x y (s.free u hx q) (s.lines v hy) k
  by_cases e0 : e = e'
  · rw [e0]
  exact (q (s.graph.disj _ (Or.inr u) _ v e0 ⟨hx,hy⟩)).elim

end Charts

#print axioms Charts.merge

end Rates.Polygon
end
end SCG.Hardy
