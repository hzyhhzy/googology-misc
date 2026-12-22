import SCGWire

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
namespace Cabling
abbrev Map (G : Graph V) (H : Graph W) (f : V → W) :=
  Incidence.Model (G.circuit Set.univ) (H.circuit Set.univ) f

variable (r : Map G H f)

def heavy (e : Set (Dart V)) (w : W) : Prop :=
  w ∉ Set.range f ∧ ∃ a ∈ r.net e, ∃ b ∈ r.net e, H.Incident w a ∧ H.Incident w b ∧ a ≠ b

theorem exclusive (a : heavy r e w) (b : heavy r d w) : e = d := by
  obtain ⟨_,i,u,j,v,g,h,m⟩ := a
  obtain ⟨_,k,p,l,q,y,z,n⟩ := b
  rcases g.four h y z m n with t|t|t|t
  · exact r.apart (t ▸ u : k ∈ _) p
  · exact r.apart (t ▸ u : l ∈ _) q
  · exact r.apart (t ▸ v : k ∈ _) p
  exact r.apart (t ▸ v : l ∈ _) q

theorem reach {U : Set W} {P : W → Prop} (a : G.Incident x e)
    (base : f x ∈ U) (start : P (f x)) (all : ∀ w, heavy r e w → w ∈ U)
    (go : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → P u → P v) :
    ∀ q ∈ r.net e, ∃ w ∈ U, H.Incident w q ∧ P w := by
  have h : e ∈ (G.circuit Set.univ).wire := ⟨x,trivial,a⟩
  obtain ⟨p,u,v⟩ := r.atPin (x := x) (p := e) trivial a
  refine (r.joined h).go (fun q => ∃ w ∈ U, H.Incident w q ∧ P w) ?_ p u ⟨_,base,v,start⟩
  rintro i c j d ⟨z,⟨_,t⟩,hi,hj⟩ ⟨w,q,rw,k⟩
  by_cases eq : i = j
  · exact ⟨w,q,eq ▸ rw,k⟩
  have ne : z ∉ Set.range f := by
    rintro ⟨y,rfl⟩
    exact t ⟨y,trivial,rfl⟩
  have l := all z ⟨ne,i,c,j,d,hi,hj,eq⟩
  refine ⟨z,l,hj,?_⟩
  rcases rw.close hi with rfl|o
  · exact k
  exact go w q z l o k

def owns (G : Graph V) (x : V) (e : Set (Dart V)) :=
  ∃ h : ∃ u, G.Incident u e, h.choose = x

theorem owns_some (g : G.Incident x e) : ∃ z, owns G z e :=
  ⟨_,⟨⟨x,g⟩,rfl⟩⟩

theorem owns_iff (h : owns G x e) : G.Incident x e := by
  obtain ⟨g,rfl⟩ := h
  exact g.choose_spec

theorem owns_unique (a : owns G x e) (b : owns G y e) : x = y := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  rfl

def fibre (x : V) : Set W := {w | w = f x ∨ ∃ e, owns G x e ∧ heavy r e w}

theorem connected (x : V) : Joined H.Adj (fibre r x) := by
  have atx : f x ∈ fibre r x := Or.inl rfl
  have fromX (P : W → Prop)
      (go : ∀ u ∈ fibre r x, ∀ v ∈ fibre r x, H.Adj u v → P u → P v)
      (B : P (f x)) : ∀ w ∈ fibre r x, P w := by
    rintro w (a|⟨e,a,b⟩)
    · exact a.symm ▸ B
    obtain ⟨q,v,_,_,i,_⟩ := b.2
    obtain ⟨z,k,c,h⟩ := reach r (owns_iff a) atx B
      (fun _ m => Or.inr ⟨_,a,m⟩) go q v
    rcases c.close i with rfl|u
    · exact h
    exact go z k w (Or.inr ⟨_,a,b⟩) u h
  refine ⟨⟨_,atx⟩,?_⟩
  intro P go y a m
  refine fromX P go ?_
  by_contra no
  exact fromX (fun w => ¬P w) (fun _ b _ c e d h => d (go _ c _ b e.symm h)) no _ a m

theorem disjoint (u : w ∈ fibre r x) (v : w ∈ fibre r y) : x = y := by
  rcases u with a|⟨e,a,m⟩ <;> rcases v with b|⟨d,b,n⟩
  · exact r.inj trivial trivial (a.symm.trans b)
  · exact (n.1 ⟨_,a.symm⟩).elim
  · exact (m.1 ⟨_,b.symm⟩).elim
  exact owns_unique a (exclusive r m n ▸ b)

theorem ends (a : owns G x e) (u : G.Incident y e) : Touches H.Adj (fibre r x) (fibre r y) := by
  obtain ⟨q,m,k⟩ := r.atPin (x := y) (p := e) trivial u
  obtain ⟨w,h,g,_⟩ := reach r (U := fibre r x) (P := fun _ => True) (owns_iff a)
    (Or.inl rfl) trivial (fun _ l => Or.inr ⟨_,a,l⟩) (by simp) _ m
  exact ⟨w,h,f y,Or.inl rfl,g.close k⟩

def minor : Minor G.Adj H.Adj where
  part := fibre r
  connected := connected r
  apart := disjoint r
  edge := by
    intro x y u
    by_cases d : x = y
    · subst y
      exact Touches.meet (x := f x) (Or.inl rfl) (Or.inl rfl)
    obtain ⟨i,rfl⟩ := u
    have h : G.Used (x,i) := fun e => d (by rw [e])
    obtain ⟨z,b⟩ := owns_some h.incident
    rcases (owns_iff b).at_line with hz|hz
    · change z = x at hz
      exact ends r (hz ▸ b) h.other
    exact (ends r (hz ▸ b) h.incident).symm (fun _ _ e => e.symm)

#print axioms minor

end Cabling

end
end SCG.Graph
