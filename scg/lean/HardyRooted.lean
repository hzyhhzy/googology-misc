import HardyMinimal

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

/-- A measured form of Light. Its root uses the previous cardinal. -/
def Rooted (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ) (f : A → ℕ) : Prop :=
  ∀ s, Sized D R Λ M f s [] (κo j) (M s)

theorem Rooted.priced (h : Rooted D R M f) : Priced D R Λ M 0 f :=
  fun s => ⟨_,level_lt (Nat.lt_succ_self _),h s⟩

theorem Rooted.more {g : A → ℕ} (h : Rooted D R M f) (w : ∀ x, f x ≤ g x) :
    Rooted D R M g :=
  fun s => (h s).relax le_rfl le_rfl (fun _ => le_rfl) w

open Upper.Parts
variable {T : Parts D R}
namespace Record

theorem parts_low (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f : A → ℕ) :
    Rooted (parts T γ M f) R amount (rates f) := by
  intro h
  change Record T γ M f at h
  refine Sized.mk (Hull.cardinal (Ω_pos _) _)
    (Short.cardinal ?_) ?_
  · exact (Nat.le_succ _).trans h.level
  intro t y ext on' _
  change Record T γ M f at t
  have q : T.seen t.log y := on'
  obtain ⟨a,e⟩ := Paid.start (l := [y]) t.paid q (by simp)
  refine ⟨a,(e.plain.fit.trans t.caps.total.1).trans (ψ_small _ _),(reoccur (h := t) e).more ?_⟩
  change t.budget+1 ≤ max h.budget t.budget + (f y+1)
  omega


end Record

variable {g : A → ℕ}
def LiveRule (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (c : ℕ) (f g : A → ℕ) : Prop :=
  ∀ {Q : Frame (j+1)} (q : Base P Q) (Y : Family Q A) (N : Q.Pt → ℕ),
    (∀ s, M (q.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) →
    (∀ s x, Y.on s x → D.on (q.atP s) x) →
    Rooted Y R N (Record.rates f) → Priced (T.assembled q Y) R γ N c g

theorem rooted_minimal (r : LiveRule T γ M k f g) (u : Enough T f g)
    (l : Λ ≤ γ) (c : Hull Λ ∅ γ) (b : Short n γ) :
    Priced D R (fee γ j) M (n+j+k+7) f := by
  have a := r (Record.project T γ M f) (Record.parts T γ M f) Record.amount
    (fun h => h.frame_le) (fun h => h.level)
    (fun h x e => History.on (h := h.toHistory) e)
    (Record.parts_low T γ M f)
  intro s
  let z : T.History γ := ⟨s,[],_,Window.initial l c,Live.nil _,trivial⟩
  let h : Record T γ M f :=
    ⟨z,M s+n+j+3,show M s ≤ _ by omega,by omega,
      b.add_one.more (by omega),trivial⟩
  obtain ⟨v,p,t⟩ := a h
  let q : Account T γ M f g := ⟨h,v,h.budget+k,Nat.le_add_right ..,p,t⟩
  have e := Account.carry u q
  refine ⟨q.endRank,ψ_small _ _,e.more ?_⟩
  change M s+n+j+3+k+4 ≤ M s+(n+j+k+7)
  omega


#print axioms rooted_minimal

end
end SCG.Hardy
