import GM.PaidLayers

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {b0 : Charge}


namespace Parts.History
variable {T : Parts D R}

def prior (T : Parts D R) (y : Gauge E S γ) :
    Gauge (E.pull (project T γ)) S Λ where
  val s l := y.val s.pt l
  bound h := (y.bound ⟨h.bad,h.all⟩).trans (level_lt (Nat.lt_succ_self _))
  ctrl := by
    intro h l u
    have a := y.ctrl (s := h.pt) (l := l) ⟨u.bad,u.all⟩
    refine Hull.name ⟨?_,a.mono le_self_add (Set.Subset.refl _)⟩
    exact C.lower (a _ h.time h.window.past (fun m => C.base (P.small m))) (y.bound ⟨u.bad,u.all⟩)
  mono e h := y.mono e.1 ⟨h.bad,h.all⟩
  step h := y.step ⟨h.bad,h.all⟩

theorem prior_light (T : Parts D R) (y : Gauge E S γ) :
    Light (E.pull (project T γ)) S :=
  ⟨prior T y,fun _ => (y.bound (Live.nil _)).le⟩

end Parts.History

open Parts.History

/-- The global offset of an auxiliary alphabet can be forgotten at
the next cardinal. Only the original starting point is paid again
when the resulting bound is brought down to the base. -/
theorem Parts.withLabels (T : Parts D R) (e : Paid b0 E S)
    (g : ∀ {Q : Frame (j+1)} (f : Base P Q) (Y : Family Q A),
      (∀ s x, Y.on s x → D.on (f.atP s) x) → Light Y R → Light (E.pull f) S →
        Paid b0 (T.assembled f Y) R) : Paid b0 D R := by
  obtain ⟨m,v⟩ := e.cost
  let a n := limit b0 (max m n)
  let F := fun n => frame T (a n)
  let f : Base P (Frame.pool F) :=
    Frame.project F P (Nat.le_succ _) (fun n => project T (a n))
  let Y := Frame.family F (fun n => parts T (a n))
  have y : Light Y R := ⟨Frame.gauge F (fun n => gauge T (a n)),fun _ => le_rfl⟩
  have c : ∀ s x, Y.on s x → D.on (f.atP s) x :=
    fun s _ h => History.on (h := s.2) h
  let u n : Gauge E S (a n) := Classical.choice (Ranked.mono v (limit_mono (le_max_left m n)))
  have w : Light (E.pull f) S := ⟨Frame.gauge F (Y := fun n => E.pull (project T (a n)))
    (fun n => prior T (u n)),fun s => ((u s.1).bound (Live.nil s.2.pt)).le⟩
  obtain ⟨n,r⟩ := (g f Y c y w).cost
  let r' := Classical.choice (Ranked.mono r (limit_mono (le_max_right m n)))
  let z : Gauge (T.assembled (project T (a n)) (parts T (a n))) R (a n) :=
    r'.pull (Frame.into F n)
  exact Paid.of_ranked e.vis ((measure z).pricedRank (limit_large b0 _) (fun s => e.vis.name s _))
    (limit_fee b0 (max m n) j)

def noParts (D : Family P A) (R : A → A → Prop) : Parts D R where
  size _ := 0
  part _ _ := False
  drop h := h.elim
  on _ h := h.elim
  inherits _ h := h.elim

theorem Paid.withLight (e : Paid b0 E S)
    (g : ∀ {Q : Frame (j+1)} (f : Base P Q), Light (E.pull f) S → Paid b0 (D.pull f) R) :
    Paid b0 D R :=
  (noParts D R).withLabels e (fun f _ _ _ w => (g f w).sub (fun _ _ h => h.1))

#print axioms Paid.withLight

end
end SCG.Upper
