import HardyTier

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

theorem key_cost {p : Stage A} {u : Stage B}
    (h : Valid D R γ M f s d p) (v : Valid E S γ M g s d u) :
    Named (2^(d+3)) (ψ (j+2) (tupleKey j p.cap u.cap)) := by
  have a : Short (d+1) (ψ (j+1) p.cap) := h.fits.size.psi (.base h.small)
    ((Nat.le_succ _).trans h.level)
  have q : Short (d+2) (tupleKey j p.cap u.cap) := a.add (v.fits.size.more (Nat.le_succ _))
  exact q.charge (tuple_small v.small) (h.level.trans (Nat.le_add_right ..))

abbrev rectCost (D : Family P A) (R : A → A → Prop) (E : Family P B) (S : B → B → Prop)
    (M : P.Pt → ℕ) (f : A → ℕ) (g : B → ℕ) (n : ℕ) :
    CostCover (D.pair E) (both R S) (budget n) M (fun x => max (f x.1) (g x.2) + 4) where
  Obj := ℕ × Stage A × Stage B
  valid s i := Valid D R (budget n) M f s i.1 i.2.1 ∧ Valid E S (budget n) M g s i.1 i.2.2
  takes i x := Fresh R i.2.1.prev x.1 ∧ Fresh S i.2.2.prev x.2
  key i := tupleKey j i.2.1.cap i.2.2.cap
  size i := 2^(i.1+3)
  bound u := tuple_small u.2.small
  ctrl u := tuple_ctrl (budget_large _) u.1.fits.name u.2.fits.name u.1.small
  fits u := key_cost u.1 u.2
  grow e h := ⟨h.1.grow e,h.2.grow e⟩
  split := by
    rintro s ⟨d,p,q⟩ x ⟨hp,hq⟩ ⟨a,b⟩ ⟨l,m⟩
    let y := max d (M s)+max (f x.1) (g x.2)
    have l1 : max d (M s)+f x.1 ≤ y := Nat.add_le_add_left (le_max_left _ _) _
    have l2 : max d (M s)+g x.2 ≤ y := Nat.add_le_add_left (le_max_right _ _) _
    have w : d ≤ y := (le_max_left _ _).trans ((Nat.le_add_right ..).trans l1)
    obtain ⟨u,hu,lu,ru⟩ := hp.step a l l1
    obtain ⟨v,hv,lv,rv⟩ := hq.step b m l2
    refine ⟨[(y,u,q),(y,p,v)],?_,?_,?_⟩
    · intro i e
      rcases List.mem_cons.mp e with rfl|e
      · exact ⟨⟨hu,hq.more w⟩,tuple_lt hp.small hq.small lu⟩
      obtain rfl := List.mem_singleton.mp e
      exact ⟨⟨hp.more w,hv⟩,add_lt_add_right lv _⟩
    · rintro t _ z _ ⟨i,o⟩ h
      by_cases k : R x.1 z.1
      · exact ⟨(y,p,v),by simp,i,by change Fresh S v.prev z.2; rw [rv]; exact o.cons (fun r => h ⟨k,r⟩)⟩
      exact ⟨(y,u,q),by simp,by change Fresh R u.prev z.1; rw [ru]; exact i.cons k,o⟩
    intro r e
    have d' : d ≤ r := height_le (k := 3) e
    simp only [load_cons,load_nil,Nat.add_zero]
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by unfold y;omega)

def prodPrice (f : A → ℕ) (g : B → ℕ) : A × B → ℕ := fun x => max (f x.1) (g x.2)+8

theorem Tiered.product (a : Tiered D R M n c f) (b : Tiered E S M n c g) :
    Tiered (D.pair E) (both R S) M (n+j+4) (c+n+j+11) (prodPrice f g) := by
  apply from_fee
  apply (rectCost D R E S M f g n).priced (budget_large _) (budget_ctrl _)
    (d := c+n+j+8) (budget_short (by omega)) (by omega)
  intro s
  let w := M s+c+j+2
  obtain ⟨u,v,l⟩ := Valid.initial a s (d := w) (by unfold w;omega) (by unfold w;omega)
  obtain ⟨p,t,z⟩ := Valid.initial b s (d := w) (by unfold w;omega) (by unfold w;omega)
  refine ⟨[(w,u,p)],?_,?_,?_⟩
  · intro o h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨v,t⟩
  · intro s' e x h
    refine ⟨(w,u,p),List.mem_singleton_self _,?_⟩
    change Fresh R u.prev x.1 ∧ Fresh S p.prev x.2
    simp [Fresh,l,z]
  rw [load_cons,load_nil,Nat.add_zero]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (show w+3 ≤ M s+(c+n+j+8) by unfold w;omega)

#print axioms Tiered.product

end
end SCG.Hardy
