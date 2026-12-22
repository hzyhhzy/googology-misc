import HardyPrior
import GM.Discharge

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

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

/-- A relative budget can use the frame's current allowance plus a uniform
    startup cost. This applies even when γ depends on an earlier label. -/
structure Shown (P : Frame j) (M : P.Pt → ℕ) (γ : O) (c : ℕ) : Prop where
  ctrl : ∀ s, Hull Λ (P.names s) γ
  short : ∀ s, Short (M s+c) γ

theorem Shown.pull (v : Shown P M γ c) (q : Base P Q) (r : ∀ s, M (q.atP s) ≤ N s) :
    Shown Q N γ c :=
  ⟨fun s => (v.ctrl _).mono le_rfl (q.names s),
    fun s => (v.short _).more (Nat.add_le_add_right (r s) _)⟩

theorem Shown.raise (v : Shown P M γ c) (l : c ≤ d) : Shown P M γ d :=
  ⟨v.ctrl,fun _ => (v.short _).more (Nat.add_le_add_left l _)⟩

theorem Shown.fee (v : Shown P M γ c) : Shown P M (Buchholz.fee γ j) (max c (j+3)+1) := by
  refine ⟨fun s => (v.ctrl s).add (Hull.cardinal (Ω_pos _) _),fun s => ?_⟩
  change Short ((M s + max c (j+3))+1) _
  exact ((v.short s).more (by omega)).add (Short.cardinal (by omega))

open Upper.Parts
variable {T : Parts D R}

def Freight (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (c : ℕ)
    (f h : A → ℕ) : Prop :=
  ∀ {Q : Frame (j+1)} (q : Base P Q) (Y : Family Q A) (N : Q.Pt → ℕ),
    (∀ s, M (q.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) →
    (∀ s x, Y.on s x → D.on (q.atP s) x) →
    Rooted Y R N (Record.rates f) → Cargo q M N γ →
    Priced (T.assembled q Y) R γ N c h

/-- A quantitative minimal bad sequence step which simultaneously imports all
    previous alphabets. Their prices are inherited, with no extra factor. -/
theorem transport (r : Freight T γ M k f h) (u : Enough T f h)
    (l : Λ ≤ γ) (v : Shown P M γ c) :
    Priced D R (fee γ j) M (c+j+k+7) f := by
  have a := r (Record.project T γ M f) (Record.parts T γ M f) Record.amount
    (fun h => h.frame_le) (fun h => h.level)
    (fun h x e => History.on (h := h.toHistory) e)
    (Record.parts_low T γ M f)
    (fun w => Record.earlier T f w)
  intro s
  let z : T.History γ := ⟨s,[],_,Window.charged l (v.ctrl s),Live.nil _,trivial⟩
  let i : Record T γ M f :=
    ⟨z,M s+c+j+3,show M s ≤ _ by omega,by omega,
      (v.short s).add_one.more (by omega),trivial⟩
  obtain ⟨o,p,t⟩ := a i
  let q : Account T γ M f h := ⟨i,o,i.budget+k,Nat.le_add_right ..,p,t⟩
  have e := Account.carry u q
  refine ⟨q.endRank,ψ_small _ _,e.more ?_⟩
  change M s+c+j+3+k+4 ≤ M s+(c+j+k+7)
  omega

def Covered (D : Family P A) (R : A → A → Prop) (γ : O)
    (M : P.Pt → ℕ) (c : ℕ) (f : A → ℕ) :=
  ∀ {Q : Frame (j+1)} (q : Base P Q) (N : Q.Pt → ℕ),
    (∀ s, M (q.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) →
    Cargo q M N γ → Priced (D.pull q) R γ N c f

theorem unload (r : Covered D R γ M k f) (l : Λ ≤ γ) (v : Shown P M γ c) :
    Priced D R (fee γ j) M (c+j+k+7) (fun x => f x+7) := by
  refine transport (T := noParts D R) (h := f) ?_
    ⟨fun x => by simp [noParts],fun _ _ z => z.elim⟩ l v
  intro Q q Y N h i _ _ y
  exact (r q N h i y).rename id (fun _ _ e => e.1) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ w => w)

#print axioms transport
#print axioms unload

end
end SCG.Hardy
