import HardyFree
import HardyBag
import SCGConnectedBound

namespace SCG.Hardy
open scoped Classical
noncomputable section


open Upper Graph Incidence
variable {A : ℕ → Type} {R : ∀ p, A p → A p → Prop} {N : ∀ p, A p → ℕ}
  {P C F : ℕ → ℕ} {p r : ℕ}

def Uniform (A : ℕ → Type) (R : ∀ p, A p → A p → Prop) (N : ∀ p, A p → ℕ) :=
  ∃ P r, Poly P ∧ ∀ p, Tiered (allOf single (A p)) (R p) (fun _ => 0)
    (P p) (tower r p) (fun x => tower r (p+N p x))

theorem uniform_of_bounds (a : Poly P) (c : Elementary C) (e : Elementary F)
    (v : ∀ p, Tiered (allOf single (A p)) (R p) (fun _ => 0) (P p) (C p)
      (fun x => F (p+N p x))) : Uniform A R N := by
  obtain ⟨r,h⟩ := c.add e
  refine ⟨P,r,a,fun p => Tiered.mono (v p) le_rfl ((Nat.le_add_right ..).trans (h _)) ?_⟩
  exact fun x => (Nat.le_add_left ..).trans (h _)

def UniformConnected := Uniform Connected (fun _ => connectedRel) (fun _ x => x.n)

def UniformFree := Uniform Free excluded (fun _ x => cost x.val)

theorem UniformFree.growth (u : UniformFree) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy := by
  obtain ⟨p,r,a,v⟩ := u
  exact FreeControl.growth (P := p) (r := r) v a

theorem components_le (x : Free p) [Fintype (Component x.val.val.2)] :
    Fintype.card (Component x.val.val.2) ≤ cost x.val := by
  have on : Function.Surjective x.val.val.2.component := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  exact (Fintype.card_le_of_surjective _ on).trans_eq (Fintype.card_fin _)

theorem piece_le (x : Free p) (i : Component x.val.val.2) : (onePart x i).n ≤ cost x.val := by
  let q := Upper.pieces x i
  have e : Function.Injective q.back := Subtype.val_injective.comp q.name.symm.injective
  have t := Fintype.card_le_of_injective _ e
  rw [Fintype.card_fin,Fintype.card_fin] at t
  exact t

def bagPrice (r t : ℕ) := 3^t*(tower r t + 3*t + 21)

theorem tower_elem (r : ℕ) : Elementary (tower r) := ⟨r,fun _ => le_rfl⟩

open Elementary in
theorem bag_elem (r : ℕ) : Elementary (bagPrice r) :=
  ((const 3).pow var).mul (((tower_elem r).add ((const 3).mul var)).add (const 21))

theorem connected_free {n d : ℕ}
    (h : Tiered (allOf single (Connected p)) connectedRel (fun _ => 0)
      n d (fun x => tower r (p+x.n))) :
    Tiered (allOf single (Free p)) (excluded p) (fun _ => 0) (n+14) (d+3*n+55)
      (fun x => bagPrice r (p+cost x.val)) := by
  let I : Free p → Type := fun x => Component x.val.val.2
  letI : ∀ x, Fintype (I x) := fun _ => Fintype.ofFinite _
  refine Tiered.bag h I onePart (fun _ _ _ _ => trivial) ?_ ?_
  · intro s x _
    have v := (components_le x).trans (Nat.le_add_left _ p)
    exact bag_weight v (fun i => tower.rise r (Nat.add_le_add_left (piece_le x i) p))
  intro s x y _ _ f inj ok
  have g (i : I x) :
      Nonempty (Minor (Upper.pieces x i).graph.Adj (Upper.pieces y (f i)).graph.Adj) := by
    obtain ⟨a,⟨m⟩⟩ := ok i
    exact ⟨Cabling.minor m⟩
  exact ⟨Pieces.assemble (Upper.pieces x) (Upper.pieces y) f (fun i => (g i).some) inj⟩

theorem UniformConnected.free (u : UniformConnected) : UniformFree := by
  obtain ⟨p,r,a,v⟩ := u
  have c := ((tower_elem r).add ((Elementary.const 3).mul a.elem)).add (Elementary.const 55)
  exact uniform_of_bounds (a.add (Poly.const 14)) c (bag_elem r) (fun n => connected_free (v n))

#print axioms UniformConnected.free
#print axioms UniformFree.growth

end
end SCG.Hardy
