import HardyGM.FlexMarch

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

/- Quantitative version of GM.MarkedEdge, based on GraphMinor GM XX §4.
   See ../GM/LICENSE-GraphMinor. -/
theorem Test.adjoin {r₀ : ℕ} (h : Test 𝓕 k n F) (cap : RootCap 𝓕 r₀)
    (v₁ : codeCount r₀ ≤ k) :
    Test (fun z => Marked.adjoin (𝓕 z)) k n (Flex.bump k F) := by
  constructor
  intro j P Ω I o w A T D M₀ W₀ c₀ i₀ time L₀ z₀ h₀ v₀ a d₀ G M u c
  let p i := ∃ s, D.on s i
  let Q (i : Subtype p) := G i.val
  let L (i : Subtype p) := M i.val
  apply Priced.all_index
  choose f hf v r using fun i : Subtype p => delete_one
    (c i.property.choose i.val i.property.choose_spec)
  have b : ∀ i, (Q i).G.roots.length ≤ r₀ := by
    intro i
    obtain ⟨B,m,z⟩ := (r i).under
    have hr : (Q i).G.roots = B.G.roots := congrArg (·.roots) z.G_eq
    rw [hr]
    exact cap.via _ _ m
  let H (i : Subtype p) := (Q i).deleteEdges {f i}
  have clock : Clocked k F W₀ (D.cut p) (time ∘ Subtype.val) (L₀ ∘ Subtype.val)
      (z₀ ∘ Subtype.val) :=
    ⟨d₀.size.pre _,fun _ => d₀.pos _,fun _ _ d => d₀.start _ _ d,
      fun _ _ d => d₀.large _ _ d⟩
  have z := h.pay h₀ (earlier v₀) a clock H L (fun s i d =>
    ⟨fun _ m => (u s i.val d).1 _ m.1,(u s i.val d).2⟩) (fun _ i _ => r i)
  have dim := (Nat.le_succ _).trans (enough v₀)
  have y := tag_paid v₀.seen dim (v₁.trans h₀) a.paid
  have b' := Posted.product v₀.seen dim (Posted.up z (Nat.le_add_right _ 2))
    (Posted.up y (by omega : i₀+2 ≤ i₀+F.steps+2))
  have z' := Posted.up b' (by simp only [Flex.bump];omega :
    i₀+F.steps+2+1 ≤ i₀+(Flex.bump k F).steps)
  let tag (i : Subtype p) : Stamped (Marked.Tag Ω r₀) :=
    (time i.val,edgeCode r₀ (Q i).G.roots (Q i) (f i),(Q i).φ (f i))
  refine z'.rename (fun i => (i,tag i)) ?_ ?_ ?_
  · exact fun s i d => ⟨d,((u _ i.val d).1 _ (hf _)).1⟩
  · intro s i d
    have a : T.price (time i.val,(Q i).φ (f i)) ≤ L₀ i.val :=
      ((u s i.val d).1 _ (hf _)).2
    have a' := Nat.le_mul_of_pos_left (L₀ i.val) (F.gain.pos (z₀ i.val))
    have l := surplus (k := k) F (d₀.pos i.val) (z₀ i.val)
    change max (F.gain (z₀ i.val)*L₀ i.val)
      (max 4 (T.price (time i.val,(Q i).φ (f i)))+8)+8 ≤
      (Flex.bump k F).gain (z₀ i.val)*L₀ i.val
    omega
  rintro s i l _ _ ⟨d,b'⟩
  rcases lt_or_ge (time i.val) (time l.val) with lt|le
  case inr => exact Or.inr le
  obtain ⟨t,w,m⟩ := d.resolve_right lt.not_ge
  obtain ⟨e,g⟩ := Stamped.value b' lt
  have nt : t (f i) = 1 := w _ (fun d => ((r i).sub d).2 rfl)
  refine Or.inl ⟨t,w,simulated_add_edge (Q := A.roll t (Q i)) (Q' := Q l) (f := f i)
    (f' := f l) (hf _) (hf _) (b i) (b l) (v i) (v l) ?_ ?_ m⟩
  · unfold edgeCode
    rw [Motion.μ,nt,Motion.word_one]
    exact e
  rw [Motion.φ,nt,A.one]
  exact g

theorem RootCap.many (p : RootCap 𝓕 m) (i : ℕ) :
    RootCap (fun z => Marked.many (𝓕 z) i) m := by
  rintro z W ⟨_,_,_,_,B,y,u,_⟩
  have v := p z B y
  rw [← u.G_eq] at v
  exact v

theorem Test.many (h : Test 𝓕 k n F) (cap : RootCap 𝓕 m) (v : codeCount m ≤ k)
    (v₂ : 2 ≤ k) (r : ℕ) :
    Test (fun z => Marked.many (𝓕 z) r) k n (repeatFee k F (2*r)) := by
  induction r with
  | zero =>
    refine h.transfer ?_
    rintro z W ⟨D,u,g,_,B,m,o,b⟩
    have e := (ncard_eq_zero (W.base.G.edgeSet_finite.subset u)).mp (Nat.le_zero.mp g)
    subst D
    exact ⟨B,m,o.trans empty_delete.symm,b.symm⟩
  | succ k ih =>
    rw [Nat.mul_succ,repeatFee]
    refine (ih.bump.union (ih.adjoin (cap.many k) v) v₂).mono ?_
    rintro z W ⟨D,u,g,y,B,m,o,l⟩
    rcases D.eq_empty_or_nonempty with a|⟨f,p⟩
    · exact Or.inl ⟨D,u,by simp [a],y,B,m,o,l⟩
    right
    have b : W.marks ⊆ (W.base.deleteEdges {f}).G.edgeSet := by
      rw [l]
      intro e z
      have i : e ∈ (W.base.deleteEdges D).G.edgeSet := o.G_eq ▸ B.subset z
      exact ⟨i.1,fun t => i.2 ((show e = f from t).symm ▸ p)⟩
    refine ⟨f,u p,y _ p,⟨_,_,b⟩,?_,IsCompletionOf.refl _,rfl⟩
    refine ⟨D \ {f},fun e z => ⟨u z.1,z.2⟩,?_,fun e z v a => y _ z.1 v a.1,B,m,?_,l⟩
    · rw [ncard_sdiff_singleton_of_mem p]
      omega
    have q : {f} ∪ (D \ {f}) = D := by
      ext
      simp only [mem_union,mem_singleton_iff,mem_sdiff]
      constructor
      · rintro (rfl|m)
        · exact p
        exact m.1
      intro m
      exact or_iff_not_imp_left.mpr fun a => ⟨m,a⟩
    have e := deleteEdges_deleteEdges W.base {f} (D \ {f})
    rw [q] at e
    exact o.trans e.symm

#print axioms Test.adjoin
#print axioms Test.many

end Flex
end
end SCG.Hardy
