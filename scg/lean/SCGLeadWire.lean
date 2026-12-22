import SCGRimLift

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g : Set (Dart W)}
open Incidence

namespace Corridor
variable {c : Corridor G t s}

def path (c : Corridor G t s) (r : Dart V) :=
  {e | ∃ p, c.Lead p r ∧ G.line p = e}

theorem Lead.run (h : c.Lead p r) (P : Set (Dart V) → Prop)
    (step : ∀ x ∈ c.path r, ∀ y ∈ c.path r,
      (G.circuit s).through ((G.circuit t).free (G.circuit s) id) x y → P x → P y) :
    P (G.line p) ↔ P (G.line r) := by
  induction h with
  | out => exact Iff.rfl
  | @step p q r m a e n h ih =>
    have hp : c.Lead p r := .step m a e n h
    have w : q.1 ∈ (G.circuit t).free (G.circuit s) id := by
      refine ⟨h.start,?_⟩
      rintro ⟨z,k,eq⟩
      exact n ((show z = q.1 from eq) ▸ k)
    have k : (G.circuit s).through ((G.circuit t).free (G.circuit s) id)
        (G.line p) (G.line q) :=
      ⟨q.1,w,e ▸ hp.used.other,h.used.incident⟩
    have u : G.line p ∈ c.path r := ⟨_,hp,rfl⟩
    have v : G.line q ∈ c.path r := ⟨_,h,rfl⟩
    exact Iff.trans ⟨step _ u _ v k,step _ v _ u k.symm⟩ (ih step)

theorem path_join (c : Corridor G t s) (m : G.Out s r) :
    Joined ((G.circuit s).through ((G.circuit t).free (G.circuit s) id)) (c.path r) := by
  refine ⟨⟨G.line r,r,.out m,rfl⟩,?_⟩
  rintro P step _ ⟨x,h,rfl⟩ u _ ⟨y,k,rfl⟩
  exact (k.run P step).mpr ((h.run P step).mp u)

theorem path_live (m : e ∈ c.path r) : e ∈ (G.circuit s).wire := by
  obtain ⟨p,h,rfl⟩ := m
  exact ⟨_,h.start,h.used.incident⟩

theorem path_hit (m : e ∈ c.path r) (k : e ∈ (G.circuit t).wire) :
    e ∈ G.border t := by
  obtain ⟨p,h,rfl⟩ := m
  exact border_iff.mpr ⟨k,_,h.away,h.used.other⟩

theorem path_uniq (a : e ∈ c.path p) (b : e ∈ c.path q) : p = q := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨v,k,d⟩ := b
  exact k.line h d |>.symm

end Corridor

end
end SCG.Graph
