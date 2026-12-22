import SCGInterval

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
open Finset
variable [Fintype V] {σ : V → I}

/-- No cell straddles the given set. -/
def Whole (s : Set V) (σ : V → I) (t : Set V) :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → σ x = σ y → x ∈ t → y ∈ t

def Admissible (G : Graph V) (s : Set V) (σ : V → I) :=
  ∀ x ∈ s, G.Shore (zoneOf s σ (σ x)) ∧ ¬s ⊆ zoneOf s σ (σ x)

def Reduced (G : Graph V) (s : Set V) (σ : V → I) :=
  ∀ t, t ⊆ s → ¬s ⊆ t → G.Shore t → Whole s σ t →
    ∀ x ∈ t, ∀ y ∈ t, σ x = σ y

def pairs (s : Set V) (σ : V → I) := {z : V × V | z.1 ∈ s ∧ z.2 ∈ s ∧ σ z.1 = σ z.2}

theorem discrete_good (G : Graph V) (j : G.Shore s) (l : ¬s.Subsingleton) :
    G.Admissible s id := by
  intro x hx
  have e : zoneOf s id (id x) = {x} := by
    ext y
    exact ⟨And.right,fun d => ⟨(show y = x from d).symm ▸ hx,d⟩⟩
  rw [e]
  obtain ⟨y,v⟩ := j.out
  exact ⟨shore_one _ ⟨y,fun (k : y = x) => v (k.symm ▸ hx)⟩,
    fun g => l (Set.subsingleton_singleton.anti g)⟩

theorem coarsen (h : G.Admissible s σ) (a : t ⊆ s) (b : ¬s ⊆ t) (c : G.Shore t)
    (d : Whole s σ t) (u : x ∈ t) :
    ∃ f : V → I, G.Admissible s f ∧ pairs s σ ⊆ pairs s f ∧ ∀ y ∈ t, f x = f y := by
  let f := fun w => if w ∈ t then σ x else σ w
  have k {w} (m : w ∈ t) : f w = σ x := if_pos m
  have k' {w} (m : w ∉ t) : f w = σ w := if_neg m
  have aux {w} (m : w ∈ s) : f w = σ x ↔ w ∈ t := by
    refine ⟨fun r => ?_,k⟩
    by_contra n
    exact n (d (a u) m (r.symm.trans (k' n)) u)
  refine ⟨f,?_,?_,fun _ v => (k u).trans (k v).symm⟩
  · intro z hz
    by_cases r : z ∈ t
    · have e : zoneOf s f (f z) = t := by
        rw [k r]
        ext v
        exact ⟨fun w => (aux w.1).mp w.2,fun w => ⟨a w,k w⟩⟩
      rw [e]
      exact ⟨c,b⟩
    have e : zoneOf s f (f z) = zoneOf s σ (σ z) := by
      ext v
      constructor
      · rintro ⟨m,q⟩
        have w : v ∉ t := fun l => r ((aux hz).mp (q.symm.trans (k l)))
        exact ⟨m,(k' w).symm.trans (q.trans (k' r))⟩
      rintro ⟨m,q⟩
      exact ⟨m,(k' (fun l => r (d m hz q l))).trans (q.trans (k' r).symm)⟩
    rw [e]
    exact h z hz
  rintro ⟨i,j⟩ ⟨m,n,q⟩
  refine ⟨m,n,?_⟩
  by_cases z : i ∈ t
  · exact (k z).trans (k (d m n q z)).symm
  exact (k' z).trans (q.trans (k' (fun r => z (d n m q.symm r))).symm)

theorem exists_reduced (j : G.Shore s) (l : ¬s.Subsingleton) :
    ∃ σ : V → V, G.Admissible s σ ∧ G.Reduced s σ := by
  have d : (univ.filter (G.Admissible s : (V → V) → Prop)).Nonempty :=
    ⟨id,mem_filter.mpr ⟨mem_univ _,discrete_good _ j l⟩⟩
  obtain ⟨σ,e,g⟩ := exists_max_image _ (fun f => mass (pairs s f)) d
  have h := (mem_filter.mp e).2
  refine ⟨σ,h,?_⟩
  intro t a b c d x u y v
  obtain ⟨f,h',q,z⟩ := coarsen h a b c d u
  by_contra n
  have p : (x,y) ∈ pairs s f := ⟨a u,a v,z y v⟩
  exact (mass.grow q p (fun k => n k.2.2)).not_ge (g _ (mem_filter.mpr ⟨mem_univ _,h'⟩))

#print axioms exists_reduced

end
end SCG.Graph
