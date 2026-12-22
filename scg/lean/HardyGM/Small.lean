import HardyGM.Retain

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT SCG.GMT.SmallBag
namespace WidthCost
variable {α β Ω I : Type} [Preorder Ω] {w : Lane} {m : ℕ}

variable {H : A → Patchwork Ω α β} {time : A → ℕ}

/-- Structural comparison of the edge labels is only required between
    objects with strictly increasing source size. -/
structure Code (H : A → Patchwork Ω α β) (time : A → ℕ) (R : A → A → Prop)
    (S : B → B → Prop) where
  label : ∀ x, (H x).G.edgeSet → B
  le : ∀ x y, time x < time y → ∀ e f, S (label x e) (label y f) →
    (H x).φ e.val ≤ (H y).φ f.val
  back : ∀ x y, time x < time y → ∀ u g, IsRealizableExpansion (H x) (H y) u g →
    (∀ e, ∃ f, g e.val = f.val ∧ S (label x e) (label y f)) → R x y

namespace Code
variable (C : Code H time R S)

def Good (D : Family P A) (E : Family P B) (g : B → ℕ) (h : A → ℕ) :=
  ∀ s x, D.on s x → (H x).IsRemovable ∧
    ∀ e, E.on s (C.label x e) ∧ g (C.label x e) ≤ h x

def amount (edges price : ℕ) := 3^edges * (price + 3*edges + 33) + 12
def weight (H : A → Patchwork Ω α β) (h : A → ℕ) (x : A) :=
  amount (H x).G.edgeSet.ncard (h x)

theorem exact_n (v : Shown P M w.start c) (l : j+1 ≤ w.top)
    (a : Posted w c E S M i g) (p : C.Good D E g h)
    (m : ℕ) (sz : extra m ≤ c) (card : ∀ s x, D.on s x → (H x).G.vertexSet.ncard = m) :
    Posted w c D (Records R time) M (i+6) (weight H h) := by
  let I := {x : A // (H x).G.vertexSet.ncard = m}
  let F : ∀ x : I, Fin m ≃ (H x.val).G.vertexSet := fun x =>
    coordEquiv (H x.val).G.vertexSet_finite x.property
  let J := fun x : I => (H x.val).G.edgeSet
  let : ∀ x, Fintype (J x) := fun x => (H x.val).G.edgeSet_finite.fintype
  let label := fun (x : I) (e : J x) =>
    (SmallBag.tag (G := H x.val) (F x) e.val,C.label x.val e)
  let _ := Fintype.ofFinite (TypeTag m)
  let _ := Fintype.ofFinite (MarchIn m)
  have k : Fintype.card (TypeTag m) ≤ c := by
    rw [← Nat.card_eq_fintype_card]
    unfold extra at sz
    exact (tag_bound m).trans (by omega)
  have q : Fintype.card (MarchIn m) ≤ c := by
    rw [← Nat.card_eq_fintype_card]
    unfold extra at sz
    exact (march_bound m).trans (by omega)
  have t : 1 ≤ c := by unfold extra at sz;omega
  have b := Posted.product v (by omega) (Posted.finite (i := i) v (by omega) k
    (allOf P (TypeTag m)) Eq (fun _ => rfl)) (Posted.up a (Nat.le_succ i))
  let code := fun x : I => (root (H x.val) (F x),Upper.pack (label x))
  have u := Posted.product v (by omega) (Posted.finite (i := i+4) v (by omega) q
    (allOf P (MarchIn m)) Eq (fun _ => rfl)) (Posted.words v l t b)
  refine u.represent (fun x y => ∃ z : I, z.val = x ∧ (H x).IsRemovable ∧ code z = y) ?_ ?_
  · intro s x hx
    let z : I := ⟨x,card s x hx⟩
    obtain ⟨r,o⟩ := p s x hx
    refine ⟨code z,⟨trivial,?_⟩,⟨z,rfl,r,rfl⟩,?_⟩
    · intro e he
      obtain ⟨i,rfl⟩ := pack_mem (h := label z) he
      exact ⟨trivial,(o i).1⟩
    have sz : Fintype.card (J z) ≤ (H x).G.edgeSet.ncard := by
      rw [← Nat.card_eq_fintype_card]
      exact le_rfl
    let r := prodPrice (fun _ : TypeTag m => 4) g
    have u := bag_weight (f := r) (u := label z) sz (d := h x+12) (by
      intro i
      have e := (o i).2
      change max 4 (g (C.label x i)) + 8 ≤ _
      omega)
    change max 4 (wordPrice r (Upper.pack (label z))) + 8 ≤ _
    rw [show h x+12+3*(H x).G.edgeSet.ncard+21 = h x+3*(H x).G.edgeSet.ncard+33 by omega] at u
    unfold weight amount
    omega
  rintro _ _ _ _ ⟨x,rfl,_,rfl⟩ ⟨y,rfl,rem,rfl⟩ b
  rcases lt_or_ge (time x.val) (time y.val) with hh|hh
  · obtain ⟨f,inj,h⟩ := pack_match (h := label x) (k := label y) b.2
    obtain ⟨u,g,z,a⟩ := match_with (c := F x) (d := F y) b.1 rem f inj
      (fun e => ⟨(h e).1,C.le _ _ hh _ _ (h e).2⟩)
    exact .inl (C.back _ _ hh u g z (fun e => ⟨f e,a e,(h e).2⟩))
  exact .inr hh

end Code
end WidthCost

#print axioms WidthCost.Code.exact_n

end
end SCG.Hardy
