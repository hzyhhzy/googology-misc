import SCGCrossing

/-! Project a cubic subdivision through any partition with at most three
edges out of each part and at most one branch vertex in each part. -/
namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W X : Type} {G : Graph V} {H : Graph W} {K : Graph X}
  {f : V → W} {π : W → X}

/-- Cubic, with no loops. Parallel edges are allowed. -/
def Full (G : Graph V) : Prop := ∀ p : Dart V, (G.mate p).1 ≠ p.1

theorem Full.used (h : G.Full) (p : Dart V) : G.Used p :=
  fun e => h p (congrArg Prod.fst e)

theorem Full.cubic (h : G.Full) (v : V) : G.CubicAt v := fun _ => h.used _

theorem Full.single [Fintype V] (h : G.Full) (v : V) : G.width {v} = 3 := by
  have u (i : Slot) : G.Out {v} (v,i) := ⟨rfl,h (v,i)⟩
  have k : G.width {v} = Fintype.card Slot := by
    rw [← crossing_card]
    let φ : Slot → G.Crossing {v} := fun i => ⟨_,u i⟩
    have bij : Function.Bijective φ := by
      constructor
      · intro i j e
        exact congrArg (fun x => x.val.2) e
      · rintro ⟨⟨w,i⟩,e,d⟩
        have eq : w = v := e
        subst w
        exact ⟨i,rfl⟩
    exact (Fintype.card_congr (Equiv.ofBijective φ bij)).symm
  exact k.trans (Fintype.card_fin 3)

def fiber (π : W → X) (x : X) := {w | π w = x}

@[simp] theorem mem_fiber {w : W} {x : X} : w ∈ fiber π x ↔ π w = x := Iff.rfl

/-- A torso records the edges between parts in separate slots. -/
structure Torso (H : Graph W) (K : Graph X) (π : W → X) where
  wire : Dart W → Dart X → Prop
  out : ∀ {q r}, wire q r → H.Out (fiber π r.1) q
  used : ∀ {q r}, wire q r → K.Used r
  same : ∀ {q r r'}, wire q r → wire q r' → r = r'
  unique : ∀ {q q' r}, wire q r → wire q' r → q = q'
  cover : ∀ {x q}, H.Out (fiber π x) q → ∃ i, wire q (x,i)
  reverse : ∀ {q r}, wire q r → wire (H.mate q) (K.mate r)

namespace Torso

theorem width [Fintype W] (t : Torso H K π) (x : X) : H.width (fiber π x) ≤ 3 := by
  choose g hg using fun q : H.Crossing (fiber π x) => t.cover q.property
  have inj : Function.Injective g := by
    intro a b h
    have l := hg a
    rw [h] at l
    exact Subtype.ext (t.unique l (hg b))
  rw [← crossing_card]
  exact (Fintype.card_le_of_injective g inj).trans_eq (Fintype.card_fin 3)

theorem empty {x : X} (h : x ∉ Set.range (π ∘ f)) : f ⁻¹' fiber π x = ∅ := by
  ext v
  exact iff_of_false (fun e => h ⟨v,e⟩) id

theorem single (inj : Function.Injective (π ∘ f)) (v : V) :
    f ⁻¹' fiber π (π (f v)) = {v} := by
  ext u
  exact inj.eq_iff

variable [Fintype V] [Fintype W]

theorem tight (t : Torso H K π) (reg : G.Full) (inj : Function.Injective (π ∘ f))
    (v : V) : H.width (fiber π (π (f v))) ≤ G.width (f ⁻¹' fiber π (π (f v))) := by
  rw [single inj,reg.single]
  exact t.width _

def project (t : Torso H K π) (a : Routing G H f) (reg : G.Full)
    (inj : Function.Injective (π ∘ f)) : Routing G K (π ∘ f) where
  inj := inj
  arc r p := ∃ q, t.wire q r ∧ a.arc q p
  used := by rintro _ _ ⟨_,w,k⟩; exact ⟨t.used w,(a.used k).2⟩
  unique := by
    rintro _ _ _ ⟨q,w,k⟩ ⟨r,v,h⟩
    obtain rfl := t.unique w v
    exact a.unique k h
  distinct := by
    rintro x i j p ⟨q,w,k⟩ ⟨r,v,l⟩
    have e : q = r := by
      by_cases h : x ∈ Set.range (π ∘ f)
      · obtain ⟨u,rfl⟩ := h
        exact a.full_distinct (t.tight reg inj u) (t.out w) (t.out v) k l
      · exact a.empty_distinct (empty h) (t.width x) (t.out w) (t.out v) k l
    subst r
    exact congrArg Prod.snd (t.same w v)
  reverse := by
    rintro _ _ ⟨q,w,k⟩
    exact ⟨_,t.reverse w,a.reverse k⟩
  branch := by
    intro v p
    constructor
    · rintro ⟨i,q,w,k⟩
      obtain ⟨hp,_⟩ := a.full_arc (t.tight reg inj v) (t.out w) k
      rw [single inj] at hp
      exact ⟨hp.1,reg.used p⟩
    · rintro ⟨e,_⟩
      have l : G.Out (f ⁻¹' fiber π (π (f v))) p := by
        rw [single inj,← e]
        exact ⟨rfl,reg p⟩
      obtain ⟨q,d,h⟩ := a.across_exists l
      obtain ⟨j,g⟩ := t.cover d
      exact ⟨j,_,g,h⟩
  turn := by
    rintro x i p h ⟨q,w,k⟩
    obtain ⟨r,l,z⟩ := a.empty_turn (empty h) (t.out w) k
    obtain ⟨j,g⟩ := t.cover l
    exact ⟨j,_,g,z⟩

theorem project_arc (t : Torso H K π) (a : Routing G H f) (reg : G.Full)
    (inj : Function.Injective (π ∘ f)) (r : Dart X) (p : Dart V) :
    (t.project a reg inj).arc r p ↔ ∃ q, t.wire q r ∧ a.arc q p := Iff.rfl

end Torso
#print axioms Torso.project
end
end SCG.Graph
