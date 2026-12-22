import SCGRelative

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
/-- A choice of representative at the moment an object is played.
Only earlier choices must remain valid, not a uniform choice function. -/
structure Encoding (D : Family P A) (R : A → A → Prop) (E : Family P B) (S : B → B → Prop) where
  rep : P.Pt → A → B → Prop
  grow : ∀ {s s' x b}, P.ext s s' → rep s x b → rep s' x b
  pick : ∀ {s x}, D.on s x → ∃ b, E.on s b ∧ rep s x b
  reflect : ∀ {s x y b b'}, rep s x b → rep s y b' → S b b' → R x y

namespace Encoding
variable (e : Encoding D R E S) {v : List B}

theorem small {s : P.Pt} {l : List A} {v : List B} {a : O} (h : Small E S γ s v a)
    (prev : ∀ ⦃s' x b⦄, P.ext s s' → Fresh R l x → e.rep s' x b → Fresh S v b) :
    Small D R γ s l a := by
  refine .mk h.ctrl ?_
  intro s' x p d f
  obtain ⟨b,u,w⟩ := e.pick d
  obtain ⟨c,g,k⟩ := h.step p u (prev p f w)
  refine ⟨c,g,small k ?_⟩
  intro t y b' q v r
  have n : Fresh R l y := fun z i => v z (List.mem_cons_of_mem _ i)
  exact (prev (P.trans p q) n r).cons (fun m =>
    v x (List.mem_cons_self ..) (e.reflect (e.grow q w) r m))
termination_by a

theorem root (e : Encoding D R E S) (g : Gauge E S γ) (s) :
    Small D R γ s [] (g.val s []) :=
  e.small (g.small [] (Live.nil _)) (by intro _ _ _ _ _ _ _ h; cases h)

theorem ranked (e : Encoding D R E S) (h : Ranked E S γ) : Ranked D R γ := by
  obtain ⟨g⟩ := h
  exact ranked_iff.mpr fun s => ⟨_,g.bound (Live.nil s),e.root g s⟩

theorem fixed (e : Encoding D R E S) (h : Fixed E S) : Fixed D R := by
  obtain ⟨n,g⟩ := h
  exact ⟨n,e.ranked g⟩

theorem light (e : Encoding D R E S) (h : Light E S) : Light D R := by
  obtain ⟨g,d⟩ := h
  have r := ranked_iff.mp (e.ranked (γ := Λ) ⟨g⟩)
  exact ⟨Small.gauge r,fun s => (e.root g s).le.trans (d s)⟩

end Encoding

theorem Fixed.represent (h : Fixed E S) (p : A → B → Prop)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ p x b)
    (back : ∀ x y b c, p x b → p y c → S b c → R x y) : Fixed D R :=
  Encoding.fixed ⟨fun _ => p,fun _ a => a,fun d => get _ _ d,fun a b => back _ _ _ _ a b⟩ h

#print axioms Fixed.represent

end
end SCG.Upper
