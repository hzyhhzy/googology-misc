import HardyGM.Places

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {A : I → Patchwork Φ S (Set S)} {V : Motion Φ}
  {ι : ColourScheme.Colour hd ↪o Φ}
  {O' : Origin P (ColourScheme.Colour hd)}


def annotated (D : Family P I) (A : I → Patchwork Φ S (Set S))
    (ι : ColourScheme.Colour hd ↪o Φ) (T : Roster P (Place χ))
    (time L z : I → ℕ) (Z : Family P (Stamped Φ)) (cost : Stamped Φ → ℕ) (θ : ℕ) :
    Family P (I × Labelled χ (Φ × Mark)) where
  on s x := D.on s x.1 ∧ Tags ι (A x.1) x.2 ∧
    (T.part (time x.1) (z x.1) (L x.1)).on s x.2.place ∧
    ∀ B ∈ x.2.place.L.arms, (marks Z θ).on s (time x.1,x.2.label B) ∧
      markCost cost (time x.1,x.2.label B) ≤ 13*L x.1
  grow e h := ⟨D.grow e h.1,h.2.1,(T.part _ _ _).grow e h.2.2.1,
    fun B d => ⟨(marks Z θ).grow e (h.2.2.2 B d).1,(h.2.2.2 B d).2⟩⟩

theorem annotate
    (a : Budgeted w c A D M i Z cost n time L z)
    (e : ∀ s x, D.on s x → ∃ X,
      ((heartClass hd T θ).part (time x) (z x) (L x)).on s X ∧ IsCompletion ι X (A x))
    (s) (x) (d : D.on s x) : ∃ y, (annotated D A ι T time L z Z cost θ).on s (x,y) := by
  obtain ⟨X,⟨v,⟨m,h⟩,b,u,t⟩,r⟩ := e s x d
  have g := isCompletedHeart_of hd t r
  let f := fun B : Arm v.P.Γ =>
    ((A x).φ (u B.toRootedHypergraph),marchPattern B.π ((A x).Δ (u B.toRootedHypergraph)))
  refine ⟨⟨v,f⟩,d,⟨h,u,g,fun _ => rfl⟩,m,?_⟩
  intro B k
  have l : B.π.length < θ := by
    rw [← B.order_eq]
    exact (v.L.order_le k).trans_lt b
  have q : u B.toRootedHypergraph ∈ (A x).G.edgeSet := by
    rw [g.E_eq]
    exact Or.inr ⟨_,⟨B,k,rfl⟩,rfl⟩
  obtain ⟨n,p⟩ := a.used _ _ d _ q
  refine ⟨⟨n,marchPattern_mem l _⟩,?_⟩
  change cost (time x,(A x).φ (u B.toRootedHypergraph))+12 ≤ 13*L x
  have := a.pos x
  omega

theorem arm_count {x : Labelled χ (Φ × Mark)} {a : Patchwork Φ S (Set S)}
    (u : Tags ι a x) : x.place.L.arms.ncard ≤ a.G.edgeSet.ncard := by
  obtain ⟨_,e,h,_⟩ := u
  let f := fun m : x.place.L.arms =>
    (⟨e m.val.toRootedHypergraph,by rw [h.E_eq]; exact Or.inr ⟨_,⟨_,m.property,rfl⟩,rfl⟩⟩ : a.G.edgeSet)
  have : Function.Injective f := by
    intro b c eq
    exact Subtype.ext (Arm.toRooted_injective
      (h.inj ⟨_,b.property,rfl⟩ ⟨_,c.property,rfl⟩ (congrArg Subtype.val eq)))
  have : Finite a.G.edgeSet := a.G.edgeSet_finite.to_subtype
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f ‹Function.Injective f›

theorem tag_budget (h : Ready (localFee F θ) P M w c)
    (a : Budgeted w c A D M i Z cost ((localFee F θ).initial w.top) time L z)
    (v : OrderedSize time z) :
    LabelBudget w c Prod.snd (annotated D A ι T time L z Z cost θ)
      M (i+2) T (taggedOrder Φ θ) (marks Z θ) (markCost cost)
      (F.initial w.top) (time ∘ Prod.fst) (fun x => 13*L x.1) (z ∘ Prod.fst) := by
  have t : F.initial w.top+patterns θ ≤ c := h.seed
  refine ⟨tags h.seen ((Nat.le_add_right ..).trans h.room) (by omega) a.paid,
    fun _ _ e => e.2,?_,fun _ _ e => e.2.2.2,fun x => Nat.mul_pos (by decide) (a.pos _),?_,?_,
    v.pre Prod.fst⟩
  · exact fun _ _ e => T.more le_rfl (Nat.le_mul_of_pos_left _ (by decide : 0 < 13)) e.2.2.1
  · exact fun _ _ e => (Nat.le_add_right _ (patterns θ)).trans (a.size _ _ e.1).1
  exact fun _ _ e => (arm_count e.2.1).trans (a.size _ _ e.1).2.2

end PaintCost
#print axioms PaintCost.annotate
#print axioms PaintCost.tag_budget
end
end SCG.Hardy
