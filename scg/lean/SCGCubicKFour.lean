import SCGFourBlocks

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
variable {l : ℕ → V} {m n : ℕ} [Fintype V]

theorem Round.clique (u : G.Linked 3) (h : G.Round l m n) (w : x ∉ arcSet l m n) :
    Nonempty (Minor (Clique (Fin 4)) G.Adj) := by
  let a := arcSet l m n
  let c := cluster G.Adj aᶜ x
  have s : c ⊆ aᶜ := cluster_sub ..
  have d : Disjoint c a := Set.disjoint_left.mpr (fun _ k => s k)
  have j : Joined G.Adj c := joined_cluster w
  have z : x ∈ c := cluster_self w
  have r : l n ∈ a := on_arc _ (by have := h.len;omega) le_rfl
  have v := u.side z (fun p => s p r)
  have k : 3 ≤ Fintype.card (G.Crossing c) := by rwa [crossing_card]
  let f : Fin 3 → G.Crossing c := fun i =>
    (Fintype.equivFin _).symm ⟨i.val,lt_of_lt_of_le i.isLt k⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun u : Fin (Fintype.card (G.Crossing c)) => u.val) ((Fintype.equivFin _).symm.injective h))
  have out (i) : G.Out a (G.mate (f i).val) := by
    have t := (f i).property
    refine ⟨?_,by rw [G.flip];exact s t.1⟩
    by_contra o
    exact t.2 (cluster_add (fun _ _ => Adj.symm) t.1 ⟨(f i).val.2,rfl⟩ o)
  choose g b p t using fun i => (show (G.mate (f i).val).1 ∈ arcSet l m n from (out i).1)
  have unique : Function.Injective g := by
    intro i j e
    have q := (t i).symm.trans ((congrArg l e).trans (t j))
    exact inj (Subtype.ext (G.flip.injective ((h.twice (out i).1).same (out i) (out j) q)))
  have hit (i) : Round.Spoke G l m n c (g i) :=
    ⟨b i,p i,_,(f i).property.1,⟨(f i).val.2,(t i).symm⟩⟩
  have A := unique.ne (by decide : (0 : Fin 3) ≠ 1)
  have B := unique.ne (by decide : (0 : Fin 3) ≠ 2)
  have C := unique.ne (by decide : (1 : Fin 3) ≠ 2)
  have sorted : ∃ i j k, g i < g j ∧ g j < g k := by
    rcases lt_or_gt_of_ne A with a|a <;> rcases lt_or_gt_of_ne B with b|b <;>
      rcases lt_or_gt_of_ne C with c|c <;>
      first | exact ⟨0,1,2,a,c⟩ | exact ⟨0,2,1,b,c⟩ | exact ⟨1,0,2,a,b⟩
            | exact ⟨1,2,0,c,b⟩ | exact ⟨2,0,1,b,a⟩ | exact ⟨2,1,0,c,a⟩
  obtain ⟨i,j',k,a,b⟩ := sorted
  exact h.wheel j d (hit i) (hit j') (hit k) a b

theorem Linked.four (h : G.Linked 3) (f : G.Full) (k : 2 < Fintype.card V) :
    Nonempty (Minor (Clique (Fin 4)) G.Adj) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨_,_,_,z,w⟩ := cycle_away (h.simple_of_large f k) f x
  exact z.clique h w

#print axioms Linked.four

end
end SCG.Graph
