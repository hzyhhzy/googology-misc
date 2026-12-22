import SCGShore

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {V W I J : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {s t u : Set V} {b : Set W} {x y z : V} {w : W}
  {p q r : Dart V}
variable {e d a : Set (Dart V)} {g h : Set (Dart W)}
open Incidence
variable [Fintype V] [Fintype W]

omit [Fintype V] in
theorem Simple.single_border (r : G.Simple) (m : s.Subsingleton)
    (a : e ∈ (G.circuit s).wire) : e ∈ G.border s := by
  obtain ⟨x,hx,p,rfl,u,rfl⟩ := a
  exact ⟨p,⟨hx,fun v => r.noLoop _ u (m v hx)⟩,rfl⟩

theorem Number.leaf (l : Number G s) (r : Number H b) (p : G.Simple)
    (m : s.Subsingleton) (n : b.Subsingleton) (v : b.Nonempty)
    (q : G.width s = H.width b) : l.Fits r := by
  obtain ⟨w,u⟩ := v
  let a := fun e => {g | e ∈ G.border s ∧ g ∈ H.border b ∧ l.port e = r.port g}
  have k (e) (h : e ∈ (G.circuit s).wire) : (a e).Nonempty := by
    have d := p.single_border m h
    obtain ⟨g,t,z⟩ := r.cover _ (q ▸ l.lt d)
    exact ⟨g,d,t,z.symm⟩
  let c : Model (G.circuit s) (H.circuit b) (fun _ => w) := {
    point := fun _ => u
    inj := fun _ h _ k _ => m h k
    net := a
    lives := fun h => ⟨border_wire h.1,border_wire h.2.1⟩
    apart := fun h k => l.inj h.1 k.1 (h.2.2.trans k.2.2.symm)
    joined := by
      intro e h
      refine ⟨k e h,?_⟩
      intro P _ g d z t j
      have eq := r.inj d.2.1 j.2.1 (d.2.2.symm.trans j.2.2)
      exact eq ▸ z
    atPin := by
      intro x e h i
      obtain ⟨g,z⟩ := k e ⟨x,h,i⟩
      obtain ⟨y,j,a⟩ := border_wire z.2.1
      exact ⟨g,z,n j u ▸ a⟩
  }
  exact ⟨q,_,c,fun _ _ h k e => ⟨h,k,e⟩⟩

#print axioms Number.leaf

end
end SCG.Graph
