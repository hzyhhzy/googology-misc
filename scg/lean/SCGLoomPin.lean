import SCGLoomCover

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {U R : Type} {B : Loom U R} {j' : U} {r' : R} {f : A.Pt → B.Pt}

abbrev Portrait (W : Type) := Σ s, Σ S : Stamp s, S.Space → W

def Pinned (A : Loom I L) (B : Loom U R) (f : A.Pt → B.Pt) (i : I) (j : U) :=
  (⟨_,A.stamp i,f ∘ A.cell i⟩ : Portrait B.Pt) = ⟨_,B.stamp j,B.cell j⟩

def Rules (A : Loom I L) (B : Loom U R) (f : A.Pt → B.Pt) :=
  ∀ i j, A.budget i = B.budget j → ∀ x y, f (A.cell i x) = B.cell j y →
    x ∈ (A.stamp i).noneAt ∨ y ∈ (B.stamp j).carry ∨
    (((A.stamp i).Address x).1 ≤ ((B.stamp j).Address y).1 ∧
      ((A.stamp i).Address x).2 ≤ ((B.stamp j).Address y).2)

set_option maxHeartbeats 1000000 in
theorem Pinned.range_eq (g : A.Pinned B f i j') :
    Set.range (f ∘ A.cell i) = Set.range (B.cell j') := by
  have u := congrArg (fun p : Portrait B.Pt => Set.range p.2.2) g
  exact u

theorem Pinned.atPt (g : A.Pinned B f i j') (x : (A.stamp i).Space) :
    (f (A.cell i x)).1 = j' := by
  have u : f (A.cell i x) ∈ Set.range (B.cell j') := by
    rw [← g.range_eq]
    exact ⟨x,rfl⟩
  obtain ⟨y,e⟩ := u
  exact congrArg Sigma.fst e.symm

theorem Pinned.tag (g : A.Pinned B f i j') : A.tag i = B.tag j' :=
  congrArg (fun p : Portrait B.Pt => p.2.1.rank.val) g

theorem Pinned.budget (g : A.Pinned B f i j') : A.budget i = B.budget j' :=
  congrArg Sigma.fst g

theorem Pinned.special (g : A.Pinned B f i j') : A.special i = B.special j' :=
  congrArg (fun p : Portrait B.Pt => p.2.1.special) g

theorem Pinned.payload (g : A.Pinned B f i j') (b : Bool) :
    f (A.cell i ((A.stamp i).pay (.inr b))) = B.cell j' ((B.stamp j').pay (.inr b)) :=
  congrArg (fun p : Portrait B.Pt => p.2.2 (p.2.1.pay (.inr b))) g

theorem Pinned.free (g : A.Pinned B f i j') (b : Fin 4) :
    f (A.cell i ((A.stamp i).free b)) = B.cell j' ((B.stamp j').free b) :=
  congrArg (fun p : Portrait B.Pt => p.2.2 (p.2.1.free b)) g

private theorem lock {V W : Type} [Fintype V] [Fintype W]
    {G : Graph V} {H : Graph W} {φ : V → W} {s t : ℕ} {S : Stamp s} {T : Stamp t}
    {a : S.Space → V} {b : T.Space → W}
    (g : Routing G H φ) (p : G.Linked 3) (e : s = t)
    (u : View S.panel.graph G a) (v : View T.panel.graph H b)
    (w : ∀ x y, φ (a x) = b y → x ∈ S.noneAt ∨ y ∈ T.carry ∨
      ((S.Address x).1 ≤ (T.Address y).1 ∧ (S.Address x).2 ≤ (T.Address y).2))
    (l : mass (((φ ∘ a) ∘ Sum.inl) ⁻¹' Set.range b)ᶜ ≤ allowance s) :
    (⟨s,S,φ ∘ a⟩ : Portrait W) = ⟨t,T,b⟩ := by
  subst t
  have h : S.Accept T φ a b := w
  obtain rfl : S = T := h.same l (g.inj.comp u.inj)
  exact congrArg (fun z => (⟨s,S,z⟩ : Portrait W)) (funext (h.fixed l u v g p))

variable [Fintype I] [Fintype U]

theorem linked (A : Loom I L) [Nonempty I] : A.graph.Linked 3 :=
  A.cyclic.linked A.full

theorem Rules.pin (w : A.Rules B f) (g : Routing A.graph B.graph f)
    (e : A.budget i = B.budget j')
    (m : mass ((f ∘ A.old i) ⁻¹' Set.range (B.cell j'))ᶜ ≤ allowance (A.budget i)) :
    A.Pinned B f i j' := by
  letI : Nonempty I := ⟨i⟩
  exact lock g A.linked e (A.view _) (B.view _) (w _ _ e) m

#print axioms Rules.pin
#print axioms Pinned.payload

end Loom

end
end SCG.Graph
