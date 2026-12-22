import HardyGM.PostWords
import HardyStamps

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

variable {w : Lane} {time : A → ℕ}

/-- A bad list of records cannot repeat a clock value. -/
theorem Posted.early (v : Shown P M w.start c) (l : j ≤ w.top)
    (h : ∀ s x, D.on s x → time x < w.setup c i) :
    Posted w c D (Records R time) M (i+1) (fun _ => 4) := by
  let V : Family P (Fin (w.setup c i)) := ⟨fun _ _ => True,fun _ _ => trivial⟩
  have a := Billing.next (Priced.discrete (w.largeAt i) (w.shown v i) V Eq (fun _ => rfl)) l
  have r := w.setup_next c i l
  have b : Posted w c V Eq M (i+1) (fun _ => 4) :=
    a.enlarge le_rfl (by rw [Fintype.card_fin];omega)
  refine b.represent (fun x y => time x = y.val)
    (fun s x e => ⟨⟨_,h s x e⟩,trivial,rfl,le_rfl⟩) ?_
  rintro x y a b v q rfl
  exact Or.inr (q.trans v.symm).le

theorem Posted.unload (v : Shown P M w.start c) (l : j ≤ w.top)
    (a : Covered D R (w.step i) M (w.setup c i) f) :
    Posted w c D R M (i+1) (fun x => f x+7) := by
  have r := w.setup_next c i l
  exact (Billing.next (Hardy.unload a (w.largeAt i) (w.shown v i)) l).enlarge le_rfl (by omega)

theorem Posted.elapsed {p : A → ℕ} (v : Shown P M w.start c) (l : j ≤ w.top)
    (a : Posted w c (D.subset (fun x => w.setup c i ≤ time x)) (Records R time)
      M (i+1) p)
    (b : ∀ s x, D.on s x → w.setup c i ≤ time x → p x+5 ≤ f x)
    (r : ∀ x, 9 ≤ f x) :
    Posted w c D (Records R time) M (i+2) f := by
  have y : Posted w c (D.subset (fun x => time x < w.setup c i)) (Records R time)
      M (i+1) (fun _ => 4) := Posted.early v l (fun _ _ h => h.2)
  exact Posted.split v l a y (fun x => w.setup c i ≤ time x)
    (fun s x h g => ⟨⟨h,g⟩,b s x h g⟩) (fun s x h g => ⟨⟨h,lt_of_not_ge g⟩,r x⟩)

theorem Lane.frame (w : Lane) (c i : ℕ) : w.top+6 ≤ w.setup c i := by
  unfold Lane.setup
  rw [Nat.pow_two]
  exact le_trans (by omega : w.top+6 ≤ c+w.top+32+i)
    (Nat.le_mul_of_pos_right _ (by omega))

#print axioms Posted.elapsed
#print axioms Posted.unload

end
end SCG.Hardy
