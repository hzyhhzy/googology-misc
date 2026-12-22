import GM.LegMin

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
theorem width_three {R : Dart V → Slot → Prop}
    (a : ∀ d, G.Out A d → ∃ i, R d i)
    (b : ∀ d e i, G.Out A d → G.Out A e → R d i → R e i → d = e) :
    G.width A ≤ 3 := by
  choose f h using fun d : ↥(G.rim A) => a _ (mem_rim.mp d.property)
  have w : Function.Injective f := fun d e z =>
    Subtype.ext (b _ _ _ (mem_rim.mp d.property) (mem_rim.mp e.property)
      (h d) (z.symm ▸ h e))
  have := Fintype.card_le_of_injective f w
  rwa [Fintype.card_coe,Fintype.card_fin] at this

structure Sides (G : SCG.Graph V) (r : V) (A B : Set V) : Prop where
  left : Joined G.Adj A
  right : Joined G.Adj B
  diff : Disjoint A B
  low : A ⊆ deep G r
  high : B ⊆ deep G r
  hitA : ∀ i, near G (N G r i) A
  hitB : ∀ i, near G (N G r i) B

namespace Trip
variable {T : Trip G r}

def block (T : Trip G r) := (T.A ∪ T.B) ∪ range T.s

theorem tight.width (h : T.tight) : G.width T.block ≤ 3 := by
  apply width_three (R := fun d i => d.1 = T.s i)
  · rintro ⟨v,j⟩ ⟨u,k⟩
    rcases u with (u|u)|⟨i,m⟩
    · exact (k (Or.inr (h.block ⟨v,u,(adj _ _ _).symm⟩ (fun z => k (Or.inl z))))).elim
    · have n : N G v j ∉ T.B ∪ T.A := by rw [union_comm];exact fun z => k (Or.inl z)
      exact (k (Or.inr (h.swap.block ⟨v,u,(adj _ _ _).symm⟩ n))).elim
    exact ⟨i,m.symm⟩
  intro d e i u w p q
  obtain ⟨x,b,g⟩ := T.hitA i
  obtain ⟨y,c,l⟩ := T.hitB i
  have a : G.TwiceIn T.block (T.s i) :=
    TwiceIn.neighbors g l (fun n => disjoint_left.mp T.diff b (n.symm ▸ c))
      (Or.inl (Or.inl b)) (Or.inl (Or.inr c))
  exact (show G.TwiceIn T.block d.1 from p.symm ▸ a).same u w (p.trans q.symm)

omit [Fintype V] in
theorem sub (T : Trip G r) : T.A ⊆ deep G r := by
  intro x b
  refine ⟨?_,fun d => T.root_off ⟨_,b,d⟩⟩
  rintro rfl
  exact T.clearA 0 _ List.mem_cons_self b

theorem tight.cover (h : T.tight) (g : Sound G) :
    ∀ x, x ≠ r → x ∈ T.block := by
  have u : ¬T.block.Subsingleton := by
    intro l
    exact (by decide : (0 : Slot) ≠ 1) (T.inj (l (Or.inr (mem_range_self 0))
      (Or.inr (mem_range_self 1))))
  have w := (g.cyclic _ h.width).resolve_left u
  have n : r ∉ T.block := by
    rintro ((b|b)|⟨i,e⟩)
    · exact away T.sub b
    · exact away T.swap.sub b
    exact T.out i ((congrArg (fun x => x ∈ T.strip i) e).mp (T.tip i))
  exact fun x b => by_contradiction fun m => b (w m n)

theorem tight.sides (h : T.tight) (g : Sound G) :
    Sides G r T.A T.B ∧ deep G r = T.A ∪ T.B := by
  have e (i : Slot) : N G r i ∈ range T.s := by
    refine (h.cover g _ (g.ne _ _)).resolve_left ?_
    exact fun t => t.elim (far T.sub (adj _ _ _)) (far T.swap.sub (adj _ _ _))
  choose f d using e
  have u : Function.Injective f := fun i j n =>
    g.inj _ ((d i).symm.trans (n ▸ d j))
  refine ⟨⟨T.left,T.right,T.diff,T.sub,T.swap.sub,?_,?_⟩,Subset.antisymm ?_ (union_subset T.sub T.swap.sub)⟩
  · intro i
    rw [← d i]
    exact T.hitA _
  · intro i
    rw [← d i]
    exact T.hitB _
  intro x b
  refine (h.cover g _ b.1).resolve_right ?_
  rintro ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective u j
  exact b.2 ⟨i,(d i).symm⟩

end Trip

theorem halves (g : Sound G) (t : Nonempty (Trip G r)) :
    ∃ A B, Sides G r A B ∧ deep G r = A ∪ B := by
  obtain ⟨T,h⟩ := Trip.choose_min t
  exact ⟨_,_,h.sides g⟩

#print axioms halves

end Cubic

end
end SCG.GMT
