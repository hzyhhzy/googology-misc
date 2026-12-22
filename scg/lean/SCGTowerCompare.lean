import SCGTowerRead

namespace SCG.Tower
noncomputable section
open F Graph Graph.Unfolding
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {s c d : State} {h : Fin 4} {i j : Idx} {l : F}
variable {φ : Body n s → Body n c} {i₁ : Pos s} {i₂ : Pos c}
theorem Step.as_enter (a : Step s h c w) (l : h = 3) : ∃ e, c = s.enter e := by
  cases a with
  | enter e => exact ⟨e,rfl⟩
  | turn => exact (outlet_ne _ l).elim

theorem Step.as_turn (a : Step s h c w) (l : h = outlet b) :
    ∃ y : High, ∃ m, ∃ e : s.x.arm b = y.val,
      c = s.turn m e ∧ w = s.tier.width y.q := by
  cases a with
  | enter => exact (outlet_ne _ l.symm).elim
  | turn m e =>
    obtain rfl := outlet_inj l
    exact ⟨_,_,_,rfl,rfl⟩

namespace Reads

theorem compare {i₁ : Pos s} {i₂ : Pos c} (g : Reads φ) (p : Pair φ i₁ i₂) :
    i₁.1.x.val ≤ i₂.1.x.val := by
  have next (a : Link i₁.1) (r : F)
      (k : ∀ z : Link i₂.1, z.port = a.port → z.w = a.w →
        a.dst.tier = z.dst.tier ∧ a.dst.x.q = z.dst.x.q ∧ z.dst.x.val = r) :
      a.dst.x.val ≤ r := by
    obtain ⟨z,o,t,u,v,l,m⟩ := g.forward p a
    obtain ⟨e,d,rfl⟩ := k z t u
    have w : a.dst.tier.Prefix o.1.tier := e.symm ▸ v
    have j := g.pair m w
    have i : a.dst.x.q = o.1.x.q := j.eq
    apply (g.compare j).trans
    apply High.le_of_seen
    rw [← i,d]
    exact l
  by_cases m : i₁.1.sat
  · have h := p.sat.mp m
    apply High.le_of_arms p.eq (m.trans ((congrArg Tier.colour p.same).trans h.symm))
    intro b
    by_cases e : ∃ y : High, i₁.1.x.arm b = y.val
    · obtain ⟨y,e⟩ := e
      rw [e]
      let a : Link i₁.1 := ⟨_,_,_,.turn m e⟩
      apply next a
      intro z t w
      obtain ⟨x,c,l,k,r⟩ := z.step.as_turn (b := b) t
      have b₁ := (High.rise e).trans (Nat.succ_le_succ (i₁.1.ok.head.2 m))
      have b₂ := (High.rise l).trans (Nat.succ_le_succ (i₂.1.ok.head.2 h))
      have d : i₁.1.tier.width y.q = i₂.1.tier.width x.q := w.symm.trans r
      rw [p.same] at d b₁
      have u := Tier.width_eq i₂.1.ok.valid b₁ b₂ d
      rw [k]
      refine ⟨?_,u,l.symm⟩
      change i₁.1.tier.cut y.q = i₂.1.tier.cut x.q
      rw [p.same,u]
    exact g.low _ _ p.pin m h _ e
  have h := g.lower _ _ p.pin m (mt p.sat.mpr m)
  apply High.decide_head p.eq h.1 (fun _ => h.2)
  intro u v
  let a : Link i₁.1 := ⟨_,_,_,.enter m⟩
  apply next a
  intro z t _
  obtain ⟨e,r⟩ := z.step.as_enter t
  rw [r]
  refine ⟨?_,p.eq,rfl⟩
  change i₁.1.tier.push i₁.1.x.q i₁.1.x.peak i₁.1.x.colour =
    i₂.1.tier.push i₂.1.x.q i₂.1.x.peak i₂.1.x.colour
  rw [p.same,p.eq,u,v]
termination_by i₁.1.rank
decreasing_by exact a.step.decr

theorem le (g : Reads φ) (e : s.tier = .base q) (z : s.x.q = 2)
    (e' : c.tier = .base q) (z' : c.x.q = 2) : s.x.val ≤ c.x.val := by
  obtain ⟨o,u⟩ := Loom.lands g.routes.some (root s)
  obtain ⟨a,b⟩ := whole o e' z'
  have h : (root s).1.tier.Prefix o.1.tier := e.symm ▸ a
  have p := g.pair u h
  apply (g.compare p).trans
  apply High.le_of_seen
  have w : o.1.x.q = 2 := p.eq.symm.trans z
  rw [w]
  exact b

#print axioms compare
#print axioms le
end Reads

end
end SCG.Tower
