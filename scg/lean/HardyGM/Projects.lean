import HardyGM.PriceJoin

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Roster P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


variable {F G : Fare} {orig : Origin P Ω}
  {ι : Ω ↪o Φ} {W : Family P (Stamped Φ)} {rate : Stamped Φ → ℕ}
  {E : I → Expanded ι α β}

variable {J : Type} {Y : Family P J} {R' : J → Patchwork Ω α β}

theorem picked {p : J → I} (a : Budgeted w c H D M i Z cost n time L z)
    (u : ∀ s y, Y.on s y → D.on s (p y)) (l : ∀ y, R' y = H (p y)) :
    Budgeted w c R' Y M i Z cost n (time ∘ p) (L ∘ p) (z ∘ p) := by
  refine ⟨a.paid,?_,fun _ => a.pos _,?_⟩
  · intro s y d
    rw [l y]
    exact a.used _ _ (u _ _ d)
  intro s y d
  unfold Fits
  rw [l y]
  exact a.size _ _ (u _ _ d)

theorem projects {p : J → I} (l : ∀ y, R' y = H (p y))
    (u : ∀ s x, D.on s x → ∃ y, Y.on s y ∧ p y = x)
    (a : Posted w c Y (Records (U.sim R') (time ∘ p)) M i (fun y => L (p y))) :
    Posted w c D (Records (U.sim H) time) M i L := by
  refine a.represent (fun x y => p y = x) ?_ ?_
  · intro s x d
    obtain ⟨y,r,e⟩ := u s x d
    exact ⟨y,r,e,(congrArg L e).le⟩
  rintro _ _ i l' rfl rfl e
  change Motion.flex U (R' i) (R' l') ∨ time (p l') ≤ time (p i) at e
  rw [l,l] at e
  exact e

def plan (D : Family P I) (H : I → Patchwork Φ α β) (C₁ C₂ : Roster P (PartialPatchwork Ω α β))
    (ι : Ω ↪o Φ) (time z L : I → ℕ) : Family P (I × Expanded ι α β) where
  on s p := D.on s p.1 ∧ p.2.whole = H p.1 ∧ (C₁.part (time p.1) (z p.1) (L p.1)).on s p.2.base ∧
    ∀ A ∈ p.2.loc, (C₂.part (time p.1) (z p.1) (L p.1)).on s (p.2.part.restrict A)
  grow e u := ⟨D.grow e u.1,u.2.1,(C₁.part _ _ _).grow e u.2.2.1,fun _ h => (C₂.part _ _ _).grow e (u.2.2.2 _ h)⟩

theorem Price.enlarge (b : Price orig U C₁ cond F) (d : Price orig U C₂ cond G)
    (t : cond → WellBehaved (support C₂.all)) :
    Price orig U (C₁.enlarge C₂) cond (joined F G) := by
  intro _ Q f Φ _ ι V cv v hz I H D N w c i W rate time L z h act a src e
  let D' := plan D H (C₁.pull f) (C₂.pull f) ι time z L
  let J := Subtype (usedIndex D')
  let Y := D'.cut (usedIndex D')
  let p := fun x : J => x.val.1
  let E := fun x : J => x.val.2
  have r : ∀ x : J, (E x).whole = H (p x) := fun x => x.property.choose_spec.2.1
  have u : ∀ s x, Y.on s x → D.on s (p x) := fun _ _ d => d.1
  have a' := picked a u r
  have base : ∀ s x, Y.on s x → ((C₁.pull f).part (time (p x)) (z (p x)) (L (p x))).on s (E x).base := fun _ _ d => d.2.2.1
  have ch : ∀ s x, Y.on s x → ∀ A ∈ (E x).loc, ((C₂.pull f).part (time (p x)) (z (p x)) (L (p x))).on s ((E x).part.restrict A) :=
    fun _ _ d => d.2.2.2
  have tq : cond → WellBehaved (support (C₂.pull f).all) := by
    intro q
    apply (t q).mono
    rintro X ⟨s,m⟩
    exact ⟨_,m⟩
  refine projects r ?_ (join_full (b.pull f) (d.pull f) cv v hz h act a'
    (src.pick (Y := Y) (p := p) u r) base ch
    (fun x => x.property) tq)
  intro s x u
  obtain ⟨X,⟨B,o,A,l,⟨n,g⟩,q⟩,r⟩ := e s x u
  let y : I × Expanded ι α β := (x,⟨H x,X,B,A,n,r,g⟩)
  have m : D'.on s y := ⟨u,rfl,o,q⟩
  exact ⟨⟨y,⟨s,m⟩⟩,m,rfl⟩

end Costs
#print axioms Costs.Price.enlarge
end
end SCG.Hardy
