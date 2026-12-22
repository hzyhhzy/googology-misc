import SCGLock

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
variable {X : Type} {D : Graph X} {a : X → V} {b : X → W} {s : Set X}
  {k : ℕ}

variable [Fintype X]

/-- A neighborhood of each site with at most one unfilled port.
An ordinary edge changes level by at most one. -/
structure Shells (D : Graph X) (k : ℕ) (dist : X → X → ℕ) : Prop where
  self : ∀ x, dist x x = 0
  step : ∀ x p, D.Used p → dist x (D.mate p).1 ≤ dist x p.1 + 1
  few : ∀ x, SingleGap D {y | dist x y ≤ 2*k}

def Defect (f : V → W) (a : X → V) (b : X → W) := {x | f (a x) ≠ b x}

theorem clear_ring {T : Set X} (h : mass T ≤ k) (δ : X → ℕ) :
    ∃ i ≤ k, ∀ x ∈ T, δ x / 2 ≠ i := by
  let S := univ.filter (· ∈ T)
  let Z := S.image (fun x => δ x / 2)
  have m : Z.card ≤ k := card_image_le.trans h
  by_contra! bad
  have e : range (k+1) ⊆ Z := by
    intro i b
    obtain ⟨x,l,w⟩ := bad i (Nat.le_of_lt_succ (mem_range.mp b))
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,l⟩,w⟩
  have := card_le_card e
  rw [card_range] at this
  omega

variable {dist : X → X → ℕ}

theorem Shells.window (u : Shells D k dist) (h : mass (Defect f a b) ≤ k) (x : X) :
    ∃ s : Set X, x ∈ s ∧ (∀ y ∈ s, dist x y ≤ 2*k) ∧ SingleGap D s ∧ Aligned D f a b s := by
  obtain ⟨i,ik,m⟩ := clear_ring h (dist x)
  let s : Set X := {y | dist x y ≤ 2*i}
  have bound (y : X) (n : y ∈ s) : dist x y ≤ 2*k := n.trans (by omega)
  refine ⟨s,by simp [s,u.self],bound,?_,?_⟩
  · exact fun _ l _ r => u.few x ⟨bound _ l.1,l.2⟩ ⟨bound _ r.1,r.2⟩
  intro p e
  have l : dist x p.1 ≤ 2*i := e.1
  have r : ¬dist x (D.mate p).1 ≤ 2*i := e.2
  have t := u.step x p e.used
  constructor
  · exact by_contradiction fun bad => m _ bad (by omega)
  exact by_contradiction fun bad => m _ bad (by omega)

variable [Fintype V] [Fintype W]

theorem Shells.localize (u : Shells D k dist) (g : View D G a) (h : View D H b)
    (m : Routing G H f) (link : G.Linked 3)
    (n : k < Fintype.card X) (v : mass (Defect f a b) ≤ k) :
    ∃ σ : X → X, Function.Bijective σ ∧ (∀ x, f (a x) = b (σ x)) ∧ ∀ x, dist x (σ x) ≤ 2*k := by
  have fixed : ∃ x, f (a x) = b x := by
    obtain ⟨x,_,w⟩ := mass.witness (v.trans_lt (n.trans_eq mass.all.symm))
    exact ⟨x,not_not.mp w⟩
  have e (x : X) : ∃ y, f (a x) = b y ∧ dist x y ≤ 2*k := by
    obtain ⟨s,l,r,t,z⟩ := u.window v x
    obtain ⟨y,q,w⟩ := g.confine h m link t z fixed (show a x ∈ a '' s from ⟨x,l,rfl⟩)
    exact ⟨_,w.symm,r y q⟩
  choose σ eq near using e
  have inj : Function.Injective σ := by
    intro x y d
    exact g.inj (m.inj ((eq x).trans ((congrArg b d).trans (eq y).symm)))
  exact ⟨σ,⟨inj,Finite.surjective_of_injective inj⟩,eq,near⟩

#print axioms Shells.localize

end
end SCG.Graph
