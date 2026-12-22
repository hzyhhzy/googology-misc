import GM.Charge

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


theorem Window.charged (l : Λ ≤ γ) (c : Hull Λ (P.names s) γ) :
    Window γ j (P.names s) (γ+1) := by
  have p := (Ω_pos _).trans_le l
  have u : γ < γ+1 := Order.lt_succ _
  have d : Λ ≤ fee γ j := l.trans le_self_add
  exact ⟨l,u,add_lt_add_right (one_lt_k (j+2)) _,
    (c _ _ (l.trans_lt u) (fun m => C.base (P.small m))).add (C.one (p.trans u)),
    (c.mono d (Set.Subset.refl _)).add (Hull.one ((Ω_pos _).trans_le d))⟩

namespace Cover

open Queue
variable {g : Cover D R γ} {L M : List g.Item}

theorem pricedWindow (b : Λ ≤ γ) (u : ∀ s, Hull Λ (P.names s) γ) (h : g.State s l L) :
    Window γ j (P.names s) (γ + 1 + g.value L) := by
  have w := controlled b h.valid
  have k : γ < γ + 1 := Order.lt_succ _
  exact (Window.charged (P := P) b (u s)).move (score_bound fun _ m => g.bound (h.valid _ m))
    (w _ _ k fun m => C.base (P.small m)) (w.mono le_self_add (Set.Subset.refl _))

theorem pricedSmall (b : Λ ≤ γ) (u : ∀ s, Hull Λ (P.names s) γ) {s : P.Pt} {l : List A} (L : List g.Item)
    (h : g.State s l L) : Small D R (fee γ j) s l (ψ j (γ + 1 + g.value L)) := by
  refine Small.mk (pricedWindow b u h).bound ?_
  intro t x e d f
  obtain ⟨M,h',r⟩ := replace h e d f
  exact ⟨_,(pricedWindow b u h').strict (add_lt_add_right r _),pricedSmall b u M h'⟩
termination_by g.value L
decreasing_by exact r

theorem paid {n : ℕ} (v0 : Visible b0 P) (g : Cover D R (limit b0 n)) (h : ∀ s, ∃ L : List g.Item,
    (∀ i ∈ L, g.valid s i) ∧
    ∀ s', P.ext s s' → ∀ x, D.on s' x → ∃ i ∈ L, g.accepts i x) : Paid b0 D R := by
  apply Paid.of_ranked v0 _ (limit_fee b0 n j)
  apply ranked_iff.mpr
  intro s
  obtain ⟨L,u,v⟩ := h s
  refine ⟨_,ψ_small _ _,pricedSmall (limit_large b0 n) (fun s => v0.name s n) (order g.key L)
    ⟨sorted ..,fun i a => u _ (mem_sort.mp a),?_⟩⟩
  intro s' e x d _
  obtain ⟨i,h,k⟩ := v s' e x d
  exact ⟨i,mem_sort.mpr h,k⟩



end Cover

namespace Parts
variable {T : Parts D R}

open History

theorem History.Measured.pricedRank (d : Measured T γ) (l : Λ ≤ γ)
    (c : ∀ s, Hull Λ (P.names s) γ) : Ranked D R (fee γ j) := by
  apply ranked_iff.mpr
  intro s
  let h : T.History γ := ⟨s,[],_,Window.charged l (c s),Live.nil _,trivial⟩
  exact ⟨_,ψ_small _ _,d.carry h⟩

theorem under (T : Parts D R) (v0 : Visible b0 P)
    (g : ∀ {Q : Frame (j+1)} (f : Base P Q) (Y : Family Q A),
      (∀ s x, Y.on s x → D.on (f.atP s) x) → Light Y R →
        Paid b0 (T.assembled f Y) R) : Paid b0 D R := by
  let F := fun n => frame T (limit b0 n)
  let f : Base P (Frame.pool F) :=
    Frame.project F P (Nat.le_succ _) (fun n => project T (limit b0 n))
  let Y := Frame.family F (fun n => parts T (limit b0 n))
  have y : Light Y R := ⟨Frame.gauge F (fun n => gauge T (limit b0 n)),fun _ => le_rfl⟩
  have c : ∀ s x, Y.on s x → D.on (f.atP s) x :=
    fun s _ h => History.on (h := s.2) h
  obtain ⟨n,⟨r⟩⟩ := (g f Y c y).cost
  let z : Gauge (T.assembled (project T (limit b0 n)) (parts T (limit b0 n))) R (limit b0 n) :=
    r.pull (Frame.into F n)
  exact Paid.of_ranked v0 ((measure z).pricedRank (limit_large b0 n) (fun s => v0.name s n)) (limit_fee b0 n j)



#print axioms under
#print axioms Cover.paid
end Parts

end
end SCG.Upper
