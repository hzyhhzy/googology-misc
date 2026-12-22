import SCGTowerLoom

namespace SCG.Tower
noncomputable section
open F Graph Graph.Unfolding
open scoped Classical
variable {k t u v : Tier} {p q r n w : ℕ} {a : F}
variable {x y z : High} {b : Bool} {s c d : State} {h : Fin 4} {i j : Idx} {l : F}
variable {a o m : Pos s} {e : Link a.1}

theorem along (b : Below a o) (start : a.1.tier.Incoming a.1.x.q w)
    (pay : ∀ (p : Pos s) (z : Link p.1), Below a p → Below (child p z) o → w ≤ z.w) :
    Tier.Above a.1.x.q a.1.tier o.1.tier ∧ a.1.x.q ≤ o.1.x.q ∧
    Seen ↑a.1.x.q a.1.x.val o.1.x.val := by
  induction b with
  | refl => exact ⟨.self,le_rfl,High.root_seen le_rfl⟩
  | @step r l z ih =>
    obtain ⟨h,t,g⟩ := ih (fun p e a b => pay p e a (b.step _))
    obtain ⟨u,v,c⟩ := z.step.preserve start (pay _ z l .refl) h t
    exact ⟨u,v,g.trans c⟩

theorem reach (b : (loom n s).Reach (down a e) o) :
    e.dst.tier.Prefix o.1.tier ∧ Seen ↑e.dst.x.q e.dst.x.val o.1.x.val := by
  have l : Below (child a e) o := b.1
  have m (p : Pos s) (z : Link p.1) (d : Below (child a e) p) (r : Below (child p z) o) :
      e.w ≤ z.w := by
    apply b.2 (down p z) _ r
    intro w
    exact Below.not_self (d.trans ((Below.prev _).trans w))
  obtain ⟨u,_,v⟩ := along l e.step.level m
  exact ⟨u.prefix,v⟩


theorem whole (a : Pos s) (e : s.tier = .base q) (z : s.x.q = 2) :
    (Tier.base q).Prefix a.1.tier ∧ Seen ↑(2:ℕ) s.x.val a.1.x.val := by
  have h : s.tier.Incoming s.x.q 3 := by
    rw [e,z]
    exact ⟨le_rfl,(Tier.base q).grows,Or.inl rfl⟩
  obtain ⟨u,_,v⟩ := along (Below.from_root a) h (fun _ b _ _ => le_trans (by decide) b.step.four)
  rw [← e,← z]
  exact ⟨u.prefix,v⟩

theorem cover (e : s.tier = .base q) (z : s.x.q = 2) (n : ℕ) :
    (loom n s).Cover ((Tier.base q).size n) := by
  intro a
  have l := (whole a e z).1
  by_cases k : Tier.base q = a.1.tier
  · exact Or.inl (congrArg (fun t : Tier => t.size n) k.symm)
  have c := l.deep k
  exact Or.inr ⟨_,Loom.Region.start,Loom.region_plain (P := fun p : Pos s =>
    (Tier.base q).Deep p.1.tier) c (edge_small n s _) (fun _ g => g.special)⟩

#print axioms reach
#print axioms cover

end
end SCG.Tower
