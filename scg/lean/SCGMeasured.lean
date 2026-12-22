import SCGHistory

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Parts
variable {T : Parts D R} {v w : List (A × O)}

def assembled (T : Parts D R) (f : Base P Q) (Y : Family Q A) : Family Q A where
  on s x := D.on (f.atP s) x ∧ ∀ y, T.part y x → Y.on s y
  grow e h := ⟨D.grow (f.mono e) h.1,fun y k => Y.grow e (h.2 y k)⟩

/-- A one-step bound in the next frame. No bound on the whole class is assumed. -/
def Rule (T : Parts D R) (γ : O) : Prop :=
  ∀ {Q : Frame (j+1)} (f : Base P Q) (Y : Family Q A),
    (∀ s x, Y.on s x → D.on (f.atP s) x) → Ranked Y R Λ →
      Ranked (T.assembled f Y) R γ

namespace History

variable {h h' : T.History γ}

theorem supports (h : T.History γ) :
    Live (T.assembled (project T γ) (parts T γ)) R h (raw h.log) :=
  ⟨h.live.bad,fun x e => ⟨h.live.all _ e,fun _ r => ⟨x,e,r⟩⟩⟩

structure Measured (T : Parts D R) (γ : O) where
  val : T.History γ → O
  scale : ∀ h, Scale γ j (P.names h.pt) h.time (val h)
  step : ∀ h h', P.ext h.pt h'.pt → h.time ≤ h'.time → ∀ x b,
    h'.log = (x,b)::h.log → val h' < val h

def measure (g : Gauge (T.assembled (project T γ) (parts T γ)) R γ) : Measured T γ where
  val h := g.val h (raw h.log)
  scale h := h.window.scaled (g.ctrl h.supports) (g.bound h.supports)
  step := by
    intro h h' e t x b l
    have u : (frame T γ).ext h h' := ⟨e,t,[(x,b)],l⟩
    have s := h'.supports
    rw [l] at s ⊢
    exact (g.step s).trans_le (g.mono u h.supports)

theorem measured (r : T.Rule γ) : Nonempty (Measured T γ) := by
  obtain ⟨g⟩ := r (project _ _) (parts _ _) (fun _ _ => on) ⟨gauge T γ⟩
  exact ⟨measure g⟩

theorem update (d : Measured T γ) (h : T.History γ) (e : P.ext h.pt s)
    (a : D.on s x) (f : Fresh R (raw h.log) x) (n : ℕ)
    (y : ∀ z, T.part z x → ∃ b < ψ j (h.time + bill j (d.val h) n),
      Small D R (fee γ j) s (z::raw h.log) b) :
    ∃ h' : T.History γ, h'.pt = s ∧ h'.time = h.time + bill j (d.val h) n + 1 ∧
      raw h'.log = x::raw h.log ∧ d.val h' < d.val h := by
  let b := ψ j (h.time + bill j (d.val h) n)
  have w := ((d.scale h).entry n).widen (P.grow e)
  have u : h.time ≤ h.time + bill j (d.val h) n + 1 :=
    le_self_add.trans le_self_add
  let h' : T.History γ :=
    ⟨s,(x,b)::h.log,_,w.succ,(h.live.grow e).cons a f,
      ⟨h.caps.grow e u,⟨w.strict (Order.lt_succ _),w.bound⟩,y⟩⟩
  exact ⟨h',rfl,rfl,rfl,d.step h h' e u x b rfl⟩

#print axioms update
end History

end Parts

end
end SCG.Upper
