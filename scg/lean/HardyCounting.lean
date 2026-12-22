import SCGSchemePath

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] {r k n : ℕ}

theorem sigma_le (p : ∀ i, Fintype.card (X i) ≤ k) :
    Fintype.card (Σ i, X i) ≤ Fintype.card I * k := by
  let f : (Σ i, X i) → I × Fin k := fun x =>
    (x.1,Fin.castLE (p x.1) (Fintype.equivFin _ x.2))
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := congrArg Prod.fst h
    have u : (Fintype.equivFin (X i) x).val = (Fintype.equivFin (X i) y).val :=
      congrArg (fun t : I × Fin k => t.2.val) h
    obtain rfl := (Fintype.equivFin (X i)).injective (Fin.ext u)
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem expand (n k : ℕ) : 1+(k+1)^n*k ≤ (k+1)^(n+1) := by
  rw [Nat.pow_succ,Nat.mul_succ]
  have := Nat.one_le_pow n (k+1) (Nat.succ_pos k)
  omega

section Unfold
open Unfolding
variable {C : Type} {E : C → Type} [∀ c, Fintype (E c)]
  {T : Unfolding E} {x : C}

theorem trunc_bound (b : ∀ p : T.Pos x, Fintype.card (E p.1) ≤ k) (n : ℕ) :
    Fintype.card {p : T.Pos x // len p ≤ n} ≤ (k+1)^n := by
  induction n with
  | zero =>
    have eq (p : {p : T.Pos x // len p ≤ 0}) : p.val = T.start x := by
      have h := p.property
      rcases cases_pos p.val with e|⟨q,a,e⟩
      · exact e
      rw [e,len_child] at h
      omega
    have le := Fintype.card_le_of_injective (fun _ : {p : T.Pos x // len p ≤ 0} => ())
      (fun p q _ => Subtype.ext ((eq p).trans (eq q).symm))
    simpa only [Fintype.card_unique,Nat.pow_zero] using le
  | succ n ih =>
    let U := {p : T.Pos x // len p ≤ n}
    let f : Unit ⊕ (Σ p : U, E p.val.1) → {p : T.Pos x // len p ≤ n+1} := Sum.elim
      (fun _ => ⟨T.start x,Nat.zero_le _⟩)
      (fun a => ⟨child a.1.val a.2,Nat.succ_le_succ a.1.property⟩)
    have h : Function.Surjective f := by
      rintro ⟨p,hp⟩
      rcases cases_pos p with rfl|⟨q,a,rfl⟩
      · exact ⟨.inl (),rfl⟩
      exact ⟨.inr ⟨⟨q,Nat.le_of_succ_le_succ hp⟩,a⟩,rfl⟩
    apply (Fintype.card_le_of_surjective f h).trans
    rw [Fintype.card_sum,Fintype.card_unique]
    refine le_trans (Nat.add_le_add_left ?_ 1) (expand n k)
    exact (sigma_le (X := fun p : U => E p.val.1) (fun p => b p.val)).trans
      (Nat.mul_le_mul_right k ih)

theorem unfold_bound (b : ∀ p : T.Pos x, Fintype.card (E p.1) ≤ k)
    (e : T.rank x ≤ n) : Fintype.card (T.Pos x) ≤ (k+1)^n := by
  let f : T.Pos x → {p : T.Pos x // len p ≤ n} := fun p =>
    ⟨p,(Nat.le_add_right ..).trans (p.2.limit.trans e)⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h => congrArg Subtype.val h)).trans
    (trunc_bound b n)

theorem branch_count (T : Unfolding E) (x : C) :
    Fintype.card (T.Branch x) ≤ Fintype.card (T.Pos x) := by
  apply Fintype.card_le_of_injective (fun p : T.Branch x => child p.1 p.2)
  exact fun _ _ h => child_inj h

end Unfold

section Tree
open Pattern
variable {A : Type} {Y : A → Type} [∀ a, Fintype (Y a)]
  {D : Kit Y} {t s : Pattern A}

theorem card_atom (a : A) : Fintype.card (atom a).Pos = 1 :=
  (Fintype.card_congr (show (atom a).Pos ≃ Unit from Equiv.refl Unit)).trans
    Fintype.card_unique

theorem card_add (t s : Pattern A) (k) :
    Fintype.card (t.add k s).Pos = Fintype.card t.Pos + Fintype.card s.Pos :=
  (Fintype.card_congr (show (t.add k s).Pos ≃ t.Pos ⊕ s.Pos from Equiv.refl _)).trans
    Fintype.card_sum

def occupied : Pattern A → Finset ℕ
  | .atom _ => ∅
  | .add t k _ => insert k (occupied t)

theorem occupied_iff : k ∈ occupied t ↔ t.UsedAt k := by
  induction t with
  | atom => simp [occupied,UsedAt]
  | add t i s ih _ => simp only [occupied,Finset.mem_insert,ih,used_add]

theorem occupied_max (g : Good D t) : (occupied t).card ≤ Fintype.card (Y t.head) := by
  have e : Set.InjOn (D.pin t.head) (occupied t) := by
    intro i h j f u
    exact D.distinguish _ _ _ (g.used (occupied_iff.mp h)) (g.used (occupied_iff.mp f)) u
  rw [← Finset.card_image_of_injOn e]
  exact Finset.card_le_univ _

def Limited (_D : Kit Y) (m : A → ℕ) (k : ℕ) (t : Pattern A) : Prop :=
  (∀ i, Fintype.card (Y (t.label i)) ≤ k) ∧
  (∀ i p j, t.Child i p j → m (t.label j) < m (t.label i))

theorem tree_limited {m : A → ℕ} (g : Good D t) (h : Limited D m k t) :
    Fintype.card t.Pos ≤ 1+(k+1)^(m t.head)*(occupied t).card := by
  induction t with
  | atom => simp [card_atom,occupied]
  | add t p s ih js =>
    have q : Limited D m k s :=
      ⟨fun i => h.1 (.inr i),fun i r j e => h.2 (.inr i) r (.inr j) e⟩
    have l := ih g.1 ⟨fun i => h.1 (.inl i),fun i r j e => h.2 (.inl i) r (.inl j) e⟩
    have b := (occupied_max g.2.1).trans (q.1 s.root)
    have p' : m s.head < m t.head :=
      h.2 (.inl t.root) p (.inr s.root) ⟨rfl,rfl,rfl⟩
    have r := (js g.2.1 q).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _).trans
      ((expand ..).trans (Nat.pow_le_pow_right (Nat.succ_pos _) p')))
    rw [card_add,head_add,occupied,Finset.card_insert_of_notMem
      (fun e => g.2.2.2 (occupied_iff.mp e)),Nat.mul_succ,← Nat.add_assoc]
    exact Nat.add_le_add l r

theorem pattern_bound {m : A → ℕ} (g : Good D t) (h : Limited D m k t)
    (a : m t.head ≤ r) : Fintype.card t.Pos ≤ (k+1)^(r+1) := by
  have u := (occupied_max g).trans (h.1 t.root)
  exact (tree_limited g h).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _).trans
    ((expand ..).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ a))))

end Tree

#print axioms unfold_bound
#print axioms pattern_bound

end
end SCG.Hardy
