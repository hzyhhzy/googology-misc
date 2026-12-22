import SCGPartition

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}

open Incidence
variable {X : Type} {K : Graph X} {u' : Set X}
  [Fintype V] [Fintype W] [Fintype X]

namespace Number

def Align (l : Number G s) (r : Number H b)
    (net : Set (Dart V) → Set (Set (Dart W))) :=
  ∀ ⦃e d⦄, e ∈ G.border s → d ∈ H.border b → l.port e = r.port d → d ∈ net e

def Fits (l : Number G s) (r : Number H b) : Prop :=
  G.width s = H.width b ∧
  ∃ f, ∃ m : Model (G.circuit s) (H.circuit b) f, l.Align r m.net

variable {l : Number G s} {r : Number H b} {k : Number K u'}

theorem Fits.refl (l : Number G s) : l.Fits l := by
  refine ⟨rfl,id,Model.identity _,?_⟩
  intro e d u v h
  exact ⟨border_wire u,(l.inj u v h).symm⟩

theorem Fits.trans (a : l.Fits r) (c : r.Fits k) : l.Fits k := by
  obtain ⟨d,f,m,p⟩ := a
  obtain ⟨t,g,n,q⟩ := c
  refine ⟨d.trans t,_,m.comp n,?_⟩
  intro x z u v e
  obtain ⟨y,b,h⟩ := r.cover _ (d ▸ l.lt u)
  exact ⟨y,p u b h.symm,q b v (h.trans e)⟩

end Number

variable {σ : V → I} {τ : W → J} {φ : I → J}
  {L : ∀ i, Number G (zoneOf s σ i)} {T : ∀ j, Number H (zoneOf b τ j)}

/-- A matched child takes its port numbering from its label. -/
def alignCells (L : ∀ i, Number G (zoneOf s σ i)) (T : ∀ j, Number H (zoneOf b τ j))
    (m : Model (G.group s σ).core (H.group b τ).core φ) :=
  ∀ i, (L i).Align (T (φ i)) m.net

theorem combine_cells (join : ∀ j, Joined H.Adj (zoneOf b τ j))
    (lim : ∀ j, H.width (zoneOf b τ j) ≤ 3)
    (m : Model (G.group s σ).core (H.group b τ).core φ)
    (u : alignCells L T m) (v : ∀ i, (L i).Fits (T (φ i))) :
    ∃ f, ∃ r : Model (G.circuit s) (H.circuit b) f, ∀ ⦃e g⦄, g ∈ m.net e → g ∈ r.net e := by
  choose f n q using fun i => (v i).2
  let fit : Fitting (G.group s σ) (H.group b τ) φ := {
    main := m
    place := f
    part := n
    narrow := group_narrow lim
    pass := group_pass join
    source := by
      intro i e a
      have t := pin_iff.mp a
      obtain ⟨g,h,p⟩ := (T (φ i)).cover _ ((v i).1 ▸ (L i).lt t)
      exact ⟨g,u i t h p.symm,q i t h p.symm⟩
    target := by
      intro i g a
      have t := pin_iff.mp a
      obtain ⟨e,h,p⟩ := (L i).cover _ ((v i).1.symm ▸ (T (φ i)).lt t)
      exact ⟨e,u i h t p,q i h t p⟩
  }
  exact ⟨_,fit.glue,fun _ _ h => fit.carries h⟩

#print axioms combine_cells

end
end SCG.Graph
