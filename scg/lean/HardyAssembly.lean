import HardyCounting
import HardyGuard

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open Pattern Relay
variable {n : ℕ}

section
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X} {t : Pattern A}

def Fit (t : Pattern A) (X : A → Type) [∀ a, Fintype (X a)] (j : ℕ) : Prop :=
  ∀ m, (∀ i, Fintype.card (X (t.label i)) ≤ m) → j ≤ Fintype.card t.Pos * m

/-- The construction in Built.make, counting the vertices during the splices. -/
theorem build_fit (h : Good D t) : ∃ (V : Type) (_inst : Fintype V) (G : Graph V),
    Nonempty (Built D t G) ∧ Fit t X (Fintype.card V) := by
  induction t with
  | atom a =>
    refine ⟨_,_,_,⟨Built.atom D a⟩,?_⟩
    intro m k
    rw [card_atom,Nat.one_mul]
    exact k ()
  | add t k s it js =>
    obtain ⟨V,tv,G,⟨b⟩,l⟩ := it h.1
    obtain ⟨W,tw,H,⟨c⟩,r⟩ := js h.2.1
    obtain ⟨v,ev⟩ := b.onto t.root (D.pin t.head k)
    obtain ⟨w,ew⟩ := c.onto s.root (D.up s.head)
    have nv : b.chart.Owns t.root v := by
      unfold Atlas.Owns
      rw [ev]
      apply b.rootFree
      intro i hi e
      exact h.2.2.2 ((D.distinguish _ k i h.2.2.1 (h.1.used hi) e).symm ▸ hi)
    have nw : c.chart.Owns s.root w := by
      unfold Atlas.Owns
      rw [ew]
      exact c.rootFree _ (fun i hi => (D.separate _ _ (h.2.1.used hi)).symm)
    refine ⟨_,_,_,⟨b.plug c h.2.2.1 nv nw ev ew⟩,?_⟩
    intro m q
    unfold Splice.Space
    rw [Fintype.card_sum,card_add,Nat.add_mul]
    exact Nat.add_le_add ((Fintype.card_subtype_le _).trans (l m (fun i => q (.inl i))))
      ((Fintype.card_subtype_le _).trans (r m (fun i => q (.inr i))))

end

def FitBuilder (B : Builder n) : Prop :=
  ∀ x, Fit (bodyTree x) (points n) (@Fintype.card _ (B.finite x))

theorem builder (n : ℕ) : ∃ B : Builder n, FitBuilder B := by
  choose V vt G h using fun c => build_fit ((grammar n).good c)
  letI := vt
  exact ⟨⟨V,vt,G,fun x => (h x).1.some⟩,fun x => (h x).2⟩

section Net
variable {C : Type} {E : C → Type} [∀ c, Fintype (E c)] {T : Unfolding E}
  {x : C} {k m : ℕ} {Q : C → Type} [∀ c, Fintype (Q c)]

theorem net_bound (d : Net (T.Half x) (fun i : T.Pos x => Q i.1))
    (h : ∀ p : T.Pos x, Fintype.card (Q p.1) ≤ k)
    (v : Fintype.card (T.Pos x) ≤ m) : Fintype.card d.Pt ≤ m*k + m*2 := by
  unfold Net.Pt
  rw [Fintype.card_sum]
  refine Nat.add_le_add ((sigma_le (X := fun i : T.Pos x => Q i.1) h).trans
    (Nat.mul_le_mul_right k v)) ?_
  apply (Fintype.card_subtype_le _).trans
  unfold Unfolding.Half
  rw [Fintype.card_prod,Fintype.card_bool]
  exact Nat.mul_le_mul_right _ ((branch_count T x).trans v)
end Net

#print axioms builder
#print axioms net_bound

end
end SCG.Hardy
