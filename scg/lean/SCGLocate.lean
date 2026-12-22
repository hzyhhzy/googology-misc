import SCGTorso

/-! Localisation on a tree of cubic parts. A part is specified by its
partition of the whole graph. No choice of a root is required. -/
namespace SCG.Graph
open Finset
noncomputable section
open scoped Classical
variable {I V W : Type} {X : I → Type} {G : Graph V} {H : Graph W}
  {K : ∀ i : I, Graph (X i)} {f : V → W}

def Linked [Fintype V] (G : Graph V) (k : ℕ) :=
  ∀ s : Set V, G.width s < k → s = ∅ ∨ sᶜ = ∅

def Cyclic [Fintype V] (G : Graph V) :=
  ∀ s : Set V, G.width s ≤ 3 → s.Subsingleton ∨ sᶜ.Subsingleton

theorem Cyclic.linked [Fintype V] (h : G.Cyclic) (reg : G.Full) : G.Linked 3 := by
  have no (s : Set V) (b : G.width s < 3) (t : s.Subsingleton) : s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have e : s = {x} := by
      ext y
      exact ⟨fun hy => t hy hx,fun he => (show y = x from he).symm ▸ hx⟩
    rw [e,reg.single] at b
    exact (lt_irrefl _ b)
  intro s l
  exact (h s l.le).imp (no s l) (no sᶜ (by rwa [width_compl]))

theorem Linked.side [Fintype V] {k : ℕ} {s : Set V} (h : G.Linked k)
    {x y} (hx : x ∈ s) (hy : y ∉ s) : k ≤ G.width s := by
  refine le_of_not_gt (fun l => ?_)
  exact (h s l).elim (fun e => Set.nonempty_iff_ne_empty.mp ⟨x,hx⟩ e)
    (fun e => Set.nonempty_iff_ne_empty.mp ⟨y,hy⟩ e)

/-- A tree of partitions. A non-singleton part at one vertex has a
complementary part at the adjacent vertex. Two positions always have
directions toward each other that together cover the whole tree. -/
structure Atlas (H : Graph W) (K : ∀ i : I, Graph (X i)) where
  origin : I
  site : ∀ i, W → X i
  part : ∀ i, Torso H (K i) (site i)
  third : ∀ i (x y : X i), ∃ w, site i w ≠ x ∧ site i w ≠ y
  edge : ∀ i x, ¬ (fiber (site i) x).Subsingleton →
    ∃ j y, ∀ w, site i w = x ↔ site j w ≠ y
  apart : ∀ i j, i ≠ j → ∃ x y, ∀ w, site i w = x ∨ site j w = y

namespace Atlas

def At (d : Atlas H K) (f : V → W) (i : I) := Function.Injective (d.site i ∘ f)

theorem not_at (d : Atlas H K) (i : I) (h : ¬ d.At f i) :
    ∃ x, ¬ (f ⁻¹' fiber (d.site i) x).Subsingleton := by
  by_contra! b
  apply h
  intro v w e
  exact b (d.site i (f w)) e rfl

variable [Fintype V] [Fintype W]

theorem locate (d : Atlas H K) (a : Routing G H f) (cyc : G.Cyclic) :
    ∃ i, d.At f i := by
  by_contra! bad
  let size (i : I) (x : X i) := (univ.filter (fun w => d.site i w = x)).card
  let big (n : ℕ) := ∃ i x, size i x = n ∧ ¬ (f ⁻¹' fiber (d.site i) x).Subsingleton
  have ex : ∃ n, big n := by
    obtain ⟨x,hx⟩ := d.not_at d.origin (bad _)
    exact ⟨_,_,x,rfl,hx⟩
  obtain ⟨i,x,sx,hx⟩ := Nat.find_spec ex
  have l := (a.width_le _).trans ((d.part i).width x)
  have small := (cyc _ l).resolve_left hx
  obtain ⟨j,y,e⟩ := d.edge i x (fun h => hx (h.preimage a.inj))
  obtain ⟨z,hz⟩ := d.not_at j (bad _)
  have ne : z ≠ y := by
    rintro rfl
    have eq : f ⁻¹' fiber (d.site j) z = (f ⁻¹' fiber (d.site i) x)ᶜ := by
      ext v
      change d.site j (f v) = z ↔ ¬ d.site i (f v) = x
      rw [e,not_not]
    exact hz (eq.symm ▸ small)
  have less : size j z < size i x := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro w hw
      have r := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,(e w).mpr (r ▸ ne)⟩
    · obtain ⟨w,u,v⟩ := d.third j y z
      intro sub
      exact v (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ w,(e w).mpr u⟩))).2
  exact less.not_ge (sx.trans_le (Nat.find_min' ex ⟨j,z,rfl,hz⟩))

def atIndex (d : Atlas H K) (a : Routing G H f) (cyc : G.Cyclic) := (d.locate a cyc).choose

def project (d : Atlas H K) (a : Routing G H f) (cyc : G.Cyclic) (reg : G.Full) :
    Routing G (K (d.atIndex a cyc)) (d.site (d.atIndex a cyc) ∘ f) :=
  (d.part _).project a reg (d.locate a cyc).choose_spec

theorem at_top (d : Atlas H K) (a : Routing G H f) (cyc : G.Cyclic) (reg : G.Full) :
    ∃ i, G.Top (K i) := ⟨_,_,⟨d.project a cyc reg⟩⟩

end Atlas
#print axioms Atlas.locate
#print axioms Atlas.project
end
end SCG.Graph
