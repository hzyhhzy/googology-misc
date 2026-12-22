import HardyTier
import SCGFiniteRank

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

variable {I : Type} {C : I → Type} {U : ∀ i, Family P (C i)}
  {T : ∀ i, C i → C i → Prop} {F : ∀ i, C i → ℕ}

abbrev blocksCost (U : ∀ i, Family P (C i)) (T : ∀ i, C i → C i → Prop)
    (M : P.Pt → ℕ) (F : ∀ i, C i → ℕ) (n : ℕ) :
    CostCover (union U) (samePart T) (budget n) M (fun x => F x.1 x.2+1) where
  Obj := Σ i, ℕ × Stage (C i)
  valid s p := Valid (U p.1) (T p.1) (budget n) M (F p.1) s p.2.1 p.2.2
  takes p y := ∃ x, y = ⟨p.1,x⟩ ∧ Fresh (T p.1) p.2.2.prev x
  key p := p.2.2.cap
  size p := 2^(p.2.1+1)
  bound h := h.small.trans (level_lt (Nat.lt_succ_self _))
  ctrl h := h.fits.name
  fits h := h.charge
  grow e h := h.grow e
  split := by
    rintro s ⟨i,d,p⟩ _ h a ⟨x,rfl,e⟩
    let v := max d (M s)+F i x
    obtain ⟨q,u,t,r⟩ := h.step (x := x) a e (le_refl v)
    refine ⟨[⟨i,v,q⟩],?_,?_,?_⟩
    · intro y m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨u,t⟩
    · rintro s' a _ _ ⟨y,rfl,g⟩ z
      refine ⟨⟨i,v,q⟩,by simp,y,rfl,?_⟩
      change Fresh (T i) q.prev y
      rw [r]
      exact g.cons fun l => z (.comp l)
    intro b w
    have z : d ≤ b := height_le (k := 1) w
    rw [load_cons,load_nil,Nat.add_zero]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (show v+1 ≤ max b (M s)+(F i x+1) by unfold v;omega)

theorem Tiered.sigma [Fintype I] (a : ∀ i, Tiered (U i) (T i) M n c (F i)) :
    Tiered (union U) (samePart T) M (n+j+4) (c+n+j+Fintype.card I+11)
      (fun x => F x.1 x.2 + 5) := by
  apply from_fee
  apply (blocksCost U T M F n).priced (budget_large _) (budget_ctrl _)
    (d := c+n+j+Fintype.card I+8) (budget_short (by omega)) (by omega)
  intro s
  let w := M s+c+j+2
  choose p h u using fun i =>
    Valid.initial (a i) s (d := w) (by unfold w;omega) (by unfold w;omega)
  let r := fun i => (⟨i,w,p i⟩ : Σ i, ℕ × Stage (C i))
  refine ⟨Finset.univ.toList.map r,?_,?_,?_⟩
  · intro z k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact h _
  · rintro _ _ ⟨i,x⟩ _
    exact ⟨r i,List.mem_map.mpr ⟨i,by simp,rfl⟩,x,rfl,by
      change Fresh (T i) (p i).prev x
      simp [Fresh,u]⟩
  refine (uniform_load _ _ (w+1) ?_).trans (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
  · intro z k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact le_rfl
  simp only [List.length_map,Finset.length_toList,Finset.card_univ]
  unfold w
  omega

abbrev singletonCost (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ)
    (h : ∀ x, R x x) (n : ℕ) :
    CostCover D R (budget n) M (fun _ => 0) where
  Obj := ULift A
  valid _ _ := True
  takes i x := x = i.down
  key _ := 0
  size _ := 2^(j+2)
  bound _ := Ω_pos _
  ctrl _ := Hull.zero
  fits _ := by
    rw [ψ,psi_zero]
    exact Short.cardinal le_rfl
  grow _ _ := trivial
  split := by
    rintro _ i _ _ _ rfl
    refine ⟨[],by simp,?_,fun _ _ => Nat.zero_le _⟩
    rintro _ _ _ _ rfl k
    exact (k (h _)).elim

theorem Tiered.finite [Fintype A] (D : Family P A) (R : A → A → Prop)
    (M : P.Pt → ℕ) (h : ∀ x, R x x) :
    Tiered D R M (0+j+4) (j+Fintype.card A+11) (fun _ => 4) := by
  apply from_fee
  apply (singletonCost D R M h 0).priced (budget_large _) (budget_ctrl _)
    (d := j+Fintype.card A+8) (budget_short (by omega)) (by omega)
  intro s
  refine ⟨(Finset.univ : Finset (ULift.{1} A)).toList,fun _ _ => trivial,?_,?_⟩
  · intro t _ x _
    exact ⟨ULift.up x,Finset.mem_toList.mpr (Finset.mem_univ (ULift.up x)),rfl⟩
  refine (uniform_load _ _ (j+2) (fun _ _ => le_rfl)).trans (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
  simp only [Finset.length_toList,Finset.card_univ,Fintype.card_ulift]
  omega

#print axioms Tiered.sigma
#print axioms Tiered.finite

end
end SCG.Hardy
