import HardyGM.Single

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
open TreesOf
namespace Rotated
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable {rot : Motion Ω}

open Costs
variable {F : Fare} {orig : Origin P Ω} {cond : Prop} {C : Roster P (PartialPatchwork Ω α β)}
  {Y : Family P (Stamped Ω)} {cost : Stamped Ω → ℕ} {z : I → ℕ}


variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))

include tree in
theorem body (cr : rot.Compatible (· ≤ ·)) (hz : cond → WellQuasiOrderedLE Ω)
    (nodes : cond → WellQuasiOrdered (Grove.sim (Grove.piece H T τ)))
    (o : Price orig rot C cond F)
    (v : Shown P M w.start c) (dim : j+K+(single F).margin ≤ w.top)
    (b : w.top+3 ≤ c) (seed : (single F).initial w.top ≤ c) (act : Active orig.credit w c 0)
    (a : Budgeted w c H D M 0 Y cost ((single F).initial w.top) time L z)
    (src : Carried orig (OrderIso.refl Ω).toOrderEmbedding H D M time L z)
    (has : ∀ s i, D.on s i → ∀ y, Station.Has (C.part (time i) (z i) (L i)) s H T τ ⟨i,y⟩) :
    Body rot D M w c (single F).steps K time L (fun i => (single F).gain (z i)) H T τ := by
  intro r _ hi k lo Q q X W Z N f i m ch _ sub _ child _
  have t : Ready (single F) Q N w c :=
    ⟨v.pull q m,by omega,b,seed⟩
  have n (s) (x : Sigma ι) (d : X.on s x) :
      (Grove.piece H T τ x).G.toHypergraph ≤ (H x.1).G.toHypergraph :=
    (tree x.1).isTreeDecomposition.cross_le ((T _).subtreeAt_subset_verts _)
      ((T _).self_mem_subtreeAt (sub s x d).2)
  have p : Budgeted w c (Grove.piece H T τ) X N i (Y.pull q) cost
      ((single F).initial w.top) (fun x => time x.1) (demand T L f) (fun x => z x.1) := by
    refine ⟨Posted.up (W := w) (c := c) (a.paid.pull q m) (Nat.zero_le _),?_,
      fun x => demand_pos a.pos,?_⟩
    · intro s x d e he
      obtain ⟨u,g⟩ := a.used _ _ (sub s x d).1 e ((n s x d).edgeSet_subset he)
      exact ⟨u,g.trans (le_max_left ..)⟩
    intro s x d
    obtain ⟨u,g,h⟩ := a.size _ _ (sub s x d).1
    exact ⟨u,(Set.ncard_le_ncard (n s x d).vertexSet_subset (H x.1).G.vertexSet_finite).trans g,
      (Set.ncard_le_ncard (n s x d).edgeSet_subset (H x.1).G.edgeSet_finite).trans h⟩
  have src' : Carried (orig.pull q) (OrderIso.refl Ω).toOrderEmbedding (Grove.piece H T τ)
      X N (fun x => time x.1) (demand T L f) (fun x => z x.1) := by
    refine ⟨fun s => (src.funds _).trans (m s),src.size.pre Sigma.fst,?_,?_⟩
    · exact fun s x d => (src.price _ _ (sub s x d).1).trans (le_max_left ..)
    intro s x d e he
    exact src.label _ _ (sub s x d).1 e ((n s x d).edgeSet_subset he)
  apply Station.single_step cr hz nodes (o.pull q) t (act.up (Nat.zero_le _)) p src' ch
  · intro s x m
    obtain ⟨u,k,l⟩ := has _ _ (sub s x m).1 x.2
    exact ⟨u,k,C.more le_rfl (le_max_left ..) l⟩
  exact fun s x d y e => ⟨child s x d y e,demand_child e f L⟩

end Rotated
#print axioms Rotated.body
end
end SCG.Hardy
