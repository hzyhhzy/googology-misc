import SCGTowerReach

namespace SCG.Tower
noncomputable section
open F Graph Graph.Unfolding
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {s c d : State} {h : Fin 4} {i j : Idx} {l : F}
abbrev Body (n : ℕ) (s : State) := (loom n s).Pt
variable {φ : Body n s → Body n c} {i₁ : Pos s} {i₂ : Pos c}

def cell (n : ℕ) {s : State} (i : Pos s) (b : Bool) : Body n s :=
  (loom n s).cell i (((loom n s).stamp i).pay (.inr b))

def marker (n : ℕ) {s : State} (i : Pos s)
    (x : Cell (Cylinder.Scale.m ((loom n s).budget i))) : Body n s :=
  (loom n s).cell i (((loom n s).stamp i).pay (.inl x))

/-- Information supplied by the three-edge arms. No relation on the
forests being compared is assumed in the high child case. -/
structure Reads (φ : Body n s → Body n c) : Prop where
  routes : Nonempty (Routing (loom n s).graph (loom n c).graph φ)
  address : (loom n s).Rules (loom n c) φ
  upper : ∀ i : Pos s, i.1.tier.special = false → ∀ x,
    (φ (marker n i x)).1.1.tier.special = false →
    i.1.tier.colour ≤ (φ (marker n i x)).1.1.tier.colour
  lower : ∀ (i : Pos s) (j : Pos c), (loom n s).Pinned (loom n c) φ i j → ¬i.1.sat → ¬j.1.sat →
    i.1.x.colour ≤ j.1.x.colour ∧ i.1.x.peak ≤ j.1.x.peak
  low : ∀ (i : Pos s) (j : Pos c), (loom n s).Pinned (loom n c) φ i j → i.1.sat → j.1.sat →
    ∀ b, (¬∃ y : High, i.1.x.arm b = y.val) → i.1.x.arm b ≤ j.1.x.arm b

namespace Reads

theorem same (g : Reads φ) (p : (loom n s).Lands (loom n c) φ i₁ i₂)
    (l : i₁.1.tier.Prefix i₂.1.tier) : i₁.1.tier = i₂.1.tier := by
  by_contra bad
  obtain ⟨e,x,z⟩ := p.barrier g.routes.some (Q := fun v : Pos c =>
    i₁.1.tier.Deep v.1.tier) (l.deep bad) (edge_small n c _) (fun _ u => u.special)
  have h := g.upper i₁ e x z.special
  exact (z.colour (φ (marker n i₁ x)).1.1.ok.valid).not_ge h

structure Pair (φ : Body n s → Body n c) (a : Pos s) (b : Pos c) : Prop where
  pin : (loom n s).Pinned (loom n c) φ a b
  same : a.1.tier = b.1.tier
  eq : a.1.x.q = b.1.x.q
  sat : a.1.sat ↔ b.1.sat

theorem pair (g : Reads φ) (p : (loom n s).Lands (loom n c) φ i₁ i₂)
    (l : i₁.1.tier.Prefix i₂.1.tier) : Pair φ i₁ i₂ := by
  have e := g.same p l
  have u := p.pin g.routes.some g.address (trim n c) (congrArg (fun t : Tier => t.size n) e)
  have m := State.tag_eq (s := i₁.1) (c := i₂.1) u.tag
  exact ⟨u,e,m.1,m.2⟩

theorem forward (g : Reads φ) (p : Pair φ i₁ i₂) (a : Link i₁.1) :
    ∃ z : Link i₂.1, ∃ o : Pos c, z.port = a.port ∧ z.w = a.w ∧
      z.dst.tier.Prefix o.1.tier ∧ Seen ↑z.dst.x.q z.dst.x.val o.1.x.val ∧
      (loom n s).Lands (loom n c) φ (child i₁ a) o := by
  obtain ⟨r,o,u,v,w,b,m⟩ := p.pin.step (l := down i₁ a) g.routes.some rfl
  have t : (loom n c).port r ≠ 0 := fun e => a.step.pos (Fin.ext (v.symm.trans e))
  obtain ⟨z,rfl⟩ := link_at u t
  exact ⟨z,o,Fin.ext v,w,(reach b).1,(reach b).2,m⟩

#print axioms forward
#print axioms pair
end Reads

end
end SCG.Tower
