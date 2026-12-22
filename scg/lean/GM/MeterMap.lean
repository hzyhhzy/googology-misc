import GM.MeterSum

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

def Family.send (D : Family P A) (f : A → B) (p : A → Prop) : Family P B where
  on s y := ∃ x, D.on s x ∧ p x ∧ f x = y
  grow := by
    rintro _ _ _ h ⟨x,d,k,rfl⟩
    exact ⟨x,D.grow h d,k,rfl⟩

def Meter.void (R : A → A → Prop) (c : ∀ s, Hull Λ (P.names s) a)
    (h : ∀ s x, ¬D.on s x) : Meter D R a where
  rank := {
    val := fun _ _ => 0
    bound := fun _ => Ω_pos _
    ctrl := fun _ => Hull.zero
    mono := fun _ _ => le_rfl
    step := fun v => (h _ _ (v.all _ (List.mem_cons_self ..))).elim }
  cap := fun _ => bot_le
  ctrl := c

def Meter.send (y : Meter D R a) {f : A → B} (e : Function.Injective f) (p : A → Prop)
    (k : ∀ x, p x → ∀ z, p z → R x z → S (f x) (f z)) :
    Meter (D.send f p) S a := by
  by_cases u : Nonempty A
  · apply y.map (Function.invFun f)
    · rintro s _ ⟨x,d,_,rfl⟩
      rwa [Function.leftInverse_invFun e x]
    rintro s _ _ ⟨x,_,i,rfl⟩ ⟨z,_,l,rfl⟩ h
    rw [Function.leftInverse_invFun e x,Function.leftInverse_invFun e z] at h
    exact k x i z l h
  exact Meter.void _ y.ctrl (fun _ _ h => u ⟨h.choose⟩)

def Meter.trim (g : Meter D R a) {U : Family P A} {T : A → A → Prop}
    (e : ∀ s x, U.on s x → D.on s x)
    (k : ∀ s x y, U.on s x → U.on s y → R x y → T x y) :
    Meter U T a := g.map id e k

def Meter.weak (g : Meter D R a) {U : Family P A}
    (e : ∀ s x, U.on s x → D.on s x) :
    Meter U R a := g.trim e (fun _ _ _ _ _ i => i)

#print axioms Meter.send

end
end SCG.Upper
