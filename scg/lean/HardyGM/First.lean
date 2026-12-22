import HardyGM.Either
import HardyGM.Later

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

theorem Shown.succ (v : Shown P M γ n) : Shown P M (γ+1) (n+1) :=
  ⟨fun s => (v.ctrl s).add (Hull.one (Ω_pos _)),fun s => (v.short s).add_one⟩

theorem Shown.ticket {b₀ : Charge} (v : Shown P M b₀.start n) (l : a < κo (j+6))
    (w : Shown P M a n) : Shown P M (Upper.ticket b₀ j a) (n+j+8) := by
  refine ⟨fun s => ticket_ctrl (b0 := b₀) v.ctrl l (w.ctrl s),fun s => ?_⟩
  have u : Short (M s+n+j+6) a := (w.short s).more (by omega)
  have t := u.psi (j := j+6) (.base l) (by omega)
  exact (((v.short s).more (by omega)).add t).more (by omega)

theorem Priced.enlarge (a : Priced D R γ M c f) (u : γ ≤ δ) (v : c ≤ d) :
    Priced D R δ M d f :=
  a.relax v u (fun _ => le_rfl) (fun _ => le_rfl)

def firstSteps (j n k : ℕ) := n+2*j+k+7+(max n (j+3)+2)+j+13

/-- The low case uses a fixed initial price. After selecting a first large x,
    both the startup amount and all the labels may change. -/
theorem first_cases (lg : Λ ≤ γ) (v : Shown P M γ n) (small : A → Prop)
    (low : Covered (D.subset small) R γ M k f)
    (high : ∀ s x, D.on s x → ¬small x → ∃ d e h,
      d+(n+j+e+7) ≤ f x+7 ∧
      Covered ((D.subset (fun y => ¬small y)).rest R s x) R γ (carryTo M s d) e h ∧
      ∀ t y, ((D.subset (fun z => ¬small z)).rest R s x).on t y → h y ≤ f y) :
    Priced D R (fee (fee γ j + 1) j) M (firstSteps j n k) (fun x => f x+12) := by
  let w := n+2*j+k+7
  have a := (unload low lg v).enlarge (show fee γ j ≤ fee γ j+1 from le_self_add)
    (show n+j+k+7 ≤ w by unfold w;omega)
  have b : Priced (D.subset (fun y => ¬small y)) R (fee γ j+1) M w (fun x => f x+7) := by
    apply Priced.enlarge _ le_rfl (show max n (j+3)+1+j+2 ≤ w by unfold w;omega)
    refine first_price (lg.trans le_self_add) v.fee ?_
    intro s x u
    obtain ⟨d,e,h,hd,r,c⟩ := high s x u.1 u.2
    exact ⟨d,_,_,hd,unload r lg (v.later s d),fun t y z => Nat.add_le_add_right (c t y z) _⟩
  exact Priced.split (lg.trans (le_self_add.trans le_self_add)) v.fee.succ a b small
    (fun _ _ h f => ⟨⟨h,f⟩,le_rfl⟩) (fun _ _ h f => ⟨⟨h,f⟩,le_rfl⟩)

#print axioms first_cases

end
end SCG.Hardy
