import SCGNetWidth

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type} {X : I → Type} [∀ i, Fintype (X i)]
namespace Net
variable {d : Net L X} {i j : I} {l r : L} {b c : Bool}
variable [Fintype I] [Fintype L]

omit [Fintype I] [Fintype L] in
theorem reaches (d : Net L X) (i : I) (x : X i) :
    ∃ y, d.atV i y ∉ fiber (d.chart i) x := by
  exact ⟨((d.part i).mate (x,0)).1,by rw [mem_fiber,chart_at]; exact d.reg i _⟩

theorem fan (d : Net L X) (i : I) (x : X i) :
    Nonempty (Fan d.graph (fiber (d.chart i) x) (d.atV i x)) := by
  have hx : d.atV i x ∈ fiber (d.chart i) x := d.chart_at _ _
  obtain ⟨y,hy⟩ := d.reaches i x
  obtain ⟨a,t⟩ := send (d.strong i x y)
  have ne : d.atV i x ≠ d.atV i y := fun e => hy (e ▸ hx)
  exact ⟨⟨a,hx,a.three (by simp [t _,ne]),fun _ k => t.tight hx hy ((d.torso i).width _) k,
    fun v hv r => by
      have z : v ≠ d.atV i y := fun e => hy (e ▸ hv)
      simp [t v,r,z]⟩⟩

def arms (d : Net L X) (i : I) : (d.torso i).Arms (d.atV i) := by
  refine ⟨fun x => (d.fan i x).some,?_⟩
  rintro ⟨x,k⟩
  obtain ⟨y,hy⟩ := d.reaches i x
  have eq : d.graph.width (fiber (d.chart i) x) = 3 :=
    ((d.torso i).width _).antisymm (d.strong i x y _ (d.chart_at _ _) hy)
  rw [← crossing_card] at eq
  choose f hf using fun q : d.graph.Crossing (fiber (d.chart i) x) => (d.torso i).cover q.property
  have inj : Function.Injective f := by
    intro r s h
    have m := hf r
    rw [h] at m
    exact Subtype.ext ((d.torso i).unique m (hf _))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,eq.trans (Fintype.card_fin _).symm⟩
  obtain ⟨q,e⟩ := bij.2 k
  exact ⟨q.val,e ▸ hf q⟩

def lift (d : Net L X) (i : I) : Routing (d.part i) d.graph (d.atV i) :=
  (d.arms i).lift

theorem arm_width (d : Net L X) (l : L) : d.graph.width (d.arm l)ᶜ ≤ 2 := by
  have sub : d.graph.rim (d.arm l)ᶜ ⊆ Finset.univ.image (d.foot l) := by
    intro p hp
    obtain ⟨b,e⟩ := leaving_arm (mem_rim.mp hp)
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ b,e.symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

variable {V : Type} [Fintype V] {G : Graph V} {f : V → d.Pt}

theorem concentrated (a : Routing G d.graph f) (u : G.Linked 3)
    {s : Set d.Pt} (w : d.graph.width sᶜ ≤ 2) {x : V} (m : f x ∈ s)
    (y : V) : f y ∈ s := by
  rw [width_compl] at w
  exact by_contradiction fun k => (by decide : ¬3 ≤ 2)
    (((u.side (s := f ⁻¹' s) (x := x) (y := y) m k).trans (a.width_le _)).trans w)

theorem no_mid (a : Routing G d.graph f) (u : G.Linked 3) (reg : G.Full)
    (x : V) (m : d.Mid) : f x ≠ d.mid m := by
  intro e
  let y := (G.mate (x,0)).1
  have k : f y ∈ d.arm m.val := concentrated a u (d.arm_width m.val)
    (x := x) (by rw [e]; exact Or.inr ⟨_,rfl⟩) _
  have h : f y ∈ (d.far m.val)ᶜ := concentrated a u
    (s := (d.far m.val)ᶜ) (by rw [compl_compl,← width_compl]; exact d.small _)
    (x := x) (by rw [e]; exact d.self _) _
  obtain ⟨g,z⟩ := k.resolve_left h
  exact reg (x,0) (a.inj (z.trans e.symm))

def InPart (d : Net L X) (f : V → d.Pt) (i : I) :=
  ∀ x, f x = d.atV i (d.chart i (f x))

theorem single_part (a : Routing G d.graph f) (u : G.Linked 3) (reg : G.Full)
    (x : V) : d.InPart f (d.home (f x)) := by
  intro y
  have h : d.home (f x) = d.home (f y) := by
    by_contra z
    obtain ⟨l,m,n⟩ := d.first z
    exact d.self _ (show d.src l ∈ d.side l from
      m.symm ▸ (show d.home (f x) ∈ d.side l from
        concentrated a u (d.small _) (x := y) n x))
  rw [h]
  cases e : f y with
  | inl p =>
    obtain ⟨i,v⟩ := p
    change d.atV i v = d.atV i (d.chart i (d.atV i v))
    rw [chart_at]
  | inr m => exact (no_mid a u reg y m e).elim

omit [Fintype I] [Fintype L] [Fintype V] in
theorem InPart.inj (h : d.InPart f i) (a : Routing G d.graph f) :
    Function.Injective (d.chart i ∘ f) := by
  intro x y e
  exact a.inj ((h x).trans ((congrArg (d.atV i) e).trans (h y).symm))

def InPart.model (h : d.InPart f i) (a : Routing G d.graph f) (reg : G.Full) :
    Routing G (d.part i) (d.chart i ∘ f) :=
  (d.torso i).project a reg (h.inj a)

#print axioms lift
#print axioms single_part
#print axioms InPart.model

end Net
end
end SCG.Graph
