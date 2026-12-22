import HardyGM.Options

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
open TreesOf
namespace Rotated
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


variable {rot : Motion Ω}
def earlier (rot : Motion Ω) (time : I → ℕ) (H : I → Patchwork Ω α β)
    (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) :=
  Records (rot.sim (Grove.piece H T τ)) (fun x => time x.1)

theorem coherent (cr : rot.Compatible (· ≤ ·))
    (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) (time : I → ℕ) :
    (Grove.strata T τ).gap (earlier rot time H T τ) := by
  intro x y z p e h
  rcases h with h|h
  · exact .inl (Grove.gap (R := rot.sim (Grove.piece H T τ))
      (fun a b => Motion.trans cr a b)
      (fun i v h₁ u h₂ a e g => rot.of_sim (Grove.linked tree i v h₁ u h₂ a e g)) p e h)
  obtain ⟨i,u,v,rfl,rfl,_⟩ := Grove.trace p le_rfl e.ge
  exact .inr h

def Body (rot : Motion Ω) (D : Family P I) (M : P.Pt → ℕ) (w : Lane) (c d K : ℕ)
    (time L G : I → ℕ) (H : I → Patchwork Ω α β)
    (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {k : ℕ}, k ≤ j+r → ∀ {Q : Frame k} (q : Base P Q)
    (U W Y : Family Q (Sigma ι)) (N : Q.Pt → ℕ) (f : Sigma ι → ℕ) (i : ℕ),
    (∀ s, M (q.atP s) ≤ N s) →
    Posted w c W (earlier rot time H T τ) N i f → Rooted Y (earlier rot time H T τ) N f →
    (∀ s x, U.on s x → (Grove.active D T).on (q.atP s) x) →
    (∀ s x, U.on s x → (Grove.strata T τ).level x = r) →
    (∀ s x, U.on s x → ∀ y, Grove.Child T x y → W.on s y) →
    (∀ s x, U.on s x → ∀ y, Grove.Child T x y → (Grove.strata T τ).level y = r → Y.on s y) →
    Posted w c U (earlier rot time H T τ) N (i+d) (fun x => G x.1*demand T L f x)

variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
  (bound : ∀ x, (Grove.strata T τ).level x ≤ K)
  (ll : ∀ i, 0 < L i) (gg : ∀ i, 0 < G i)

theorem local_rule (b : Body rot D M w c d K time L G H T τ) :
    LocalStep ((catalogue tree).trim bound) (Grove.active D T) (earlier rot time H T τ)
      M w c K (inherited tree bound L ll) ⟨d,inherited tree bound G gg⟩ := by
  intro r p q k m Q u U W Y N f V i z e a cw cy sub level below exact'
  let C := catalogue tree
  let F := represented tree U
  have on : ∀ s y, F.on s y → (Grove.active D T).on (u.atP s) y := by
    rintro s _ ⟨x,h,rfl⟩
    exact C.rep_on Grove.active_closed (sub _ _ h)
  have lh : ∀ s y, F.on s y → (Grove.strata T τ).level y = r := by
    rintro s _ ⟨x,h,rfl⟩
    exact (C.twin x).level.trans (level s x h)
  have t := b r p q m u F W Y N f i z cw cy on lh
    (by rintro s _ ⟨x,h,rfl⟩ y v; exact below s x h y v)
    (by rintro s _ ⟨x,h,rfl⟩ y v; exact exact' s x h y v)
  refine t.rename C.rep (fun _ x h => ⟨x,h,rfl⟩) ?_ ?_
  · intro s x _
    change G ((catalogue tree).rep x).1 * _ ≤ G x.1 * V x
    rw [rep_index]
    apply Nat.mul_le_mul_left
    apply demand_le
    · rw [rep_index]
      exact e x
    exact fun _ p => a _ _ p
  intro s x y hx hy r
  change rot.flex (Grove.piece H T τ ((catalogue tree).rep x))
    (Grove.piece H T τ ((catalogue tree).rep y)) ∨
    time ((catalogue tree).rep y).1 ≤ time ((catalogue tree).rep x).1 at r
  rw [rep_index,rep_index,rep_piece tree (sub _ _ hx),rep_piece tree (sub _ _ hy)] at r
  exact r

include tree bound ll gg in
theorem bill (cr : rot.Compatible (· ≤ ·)) (b : Body rot D M w c d K time L G H T τ)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top) :
    Priced D (Records (rot.sim H) time) (w.start + κo (w.top+4)) M
      (firstCost w c d K) (fun x => factor K (Pieces.capacity (H x).G) (G x)*L x) := by
  let C := catalogue tree
  let U := C.trim bound
  let F : Tariff U := ⟨d,inherited tree bound G gg⟩
  have h := local_rule tree bound ll gg b
  have a := LocalStep.priced (T := U) (R := earlier rot time H T τ)
    (C.gap (R := earlier rot time H T τ) bound (coherent cr tree time)) (C.closed bound Grove.active_closed)
    h v dim bound (fun x => Grove.height_pos x.1 x.2)
  have k : (F.iter K).steps ≤ 2^K*(d+5) := (Nat.le_add_right ..).trans_eq (Tariff.levels F K)
  refine (a.enlarge le_rfl (show w.setup c (F.iter K).steps ≤ firstCost w c d K from
    Nat.pow_le_pow_left (Nat.add_le_add_left k _) _)).rename
    (fun i : I => (⟨i,(T i).root⟩ : Sigma ι))
    (fun _ i e => ⟨e,(T i).root_mem⟩) ?_ ?_
  · intro s i _
    let x : Sigma ι := ⟨i,(T i).root⟩
    change (F.iter K).gain x * L i ≤ _ * L i
    apply Nat.mul_le_mul_right
    exact Tariff.weight ((block_bound tree (K+1) x).le.trans (le_max_right ..))
      (le_max_left ..) K
  intro s x y _ _ h
  exact Or.imp (fun e => Grove.Orbit.at_root cr tree e) id h


end Rotated
#print axioms Rotated.bill
end
end SCG.Hardy
