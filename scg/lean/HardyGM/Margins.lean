import HardyGM.Margin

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

variable {T : Layers A} {K : ℕ} {V W Y Z : Family Q A} {B₀ L : Flow T} {w : Lane}
  {H C : Tariff T}
open Upper.Layers

theorem Margin.lower (ih : Margin T D R M w c (r+1) B₀ H)
    (g : T.gap R) (cl : T.Closed D) (h : LocalStep T D R M w c K B₀ C)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top) (l : 0 < r) (u : r ≤ K) :
    Margin T D R M w c r B₀ (H.lower C) := by
  intro k e Q q Z N L i cost base z
  let F := (H.row C).gain
  let B := F.times L
  let a := i+(H.row C).steps
  have d : k ≤ w.top := by omega
  have v' := v.pull q cost
  have t : Posted w c (T.stratum D q r Z) R N a B :=
    ih.stratum g cl h v dim l u e q cost base z
  have dz : Posted w c Z R N a B := Posted.grow z (Nat.le_add_right ..) (F.covers L)
  let low := Family.merge (fun x => T.level x = r) (T.stratum D q r Z) Z
  have lo : Posted w c low R N (a+1) (Tariff.pack.times B) := by
    apply Posted.merge v' d t dz
    all_goals exact fun x => (Nat.add_le_add_left (show 5 ≤ 6 by decide) _).trans (Tariff.pack_room B x)
  have hi := ih k (by omega) q low N _ _ cost
    (fun x => (base x).trans ((F.covers L x).trans (Tariff.pack.covers B x))) lo
  change Posted w c _ _ _ (i+((H.row C).steps+1+H.steps+1)) ((H.wrap.times F).times L)
  rw [Flow.assoc]
  have small := Posted.up t (show a ≤ a+1+H.steps by omega)
  apply Posted.up (i := a+1+H.steps+1) _ (by unfold a;omega)
  refine Posted.split v' d small hi (fun x => T.level x = r)
    (fun _ x h e => ⟨⟨h,e⟩,H.wrap_width B x⟩) ?_
  intro s x y m
  refine ⟨⟨y.1,lt_of_le_of_ne y.2.1 (Ne.symm m),?_⟩,H.wrap_room B x⟩
  intro t p z
  have path := p.mono (Nat.le_succ r)
  rcases (Nat.le_of_lt_succ z).eq_or_lt with eq|lt
  · exact Family.merge_left eq ⟨⟨cl.path y.1 path,eq.ge,fun _ q i =>
      y.2.2 _ (path.trans eq.ge q) i⟩,eq⟩
  exact Family.merge_right lt.ne (y.2.2 t path lt)

theorem LocalStep.over (g : T.gap R) (cl : T.Closed D) (h : LocalStep T D R M w c K B₀ C)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top)
    (bounded : ∀ x, T.level x ≤ K) (k : ℕ) (l : 0 < r) (u : r+k = K+1) :
    Margin T D R M w c r B₀ (C.iter k) := by
  induction k generalizing r with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _
    apply Posted.empty
    exact fun _ x a => (show ¬r ≤ K by omega) (a.2.1.trans (bounded x))
  | succ k ih =>
    exact (ih (r := r+1) (by omega) (by omega)).lower g cl h v dim l (by omega)

theorem LocalStep.all (g : T.gap R) (cl : T.Closed D) (h : LocalStep T D R M w c K B₀ C)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top)
    (bounded : ∀ x, T.level x ≤ K) (pos : ∀ x, 0 < T.level x) :
    Posted w c D R M (C.iter K).steps ((C.iter K).gain.times B₀) := by
  have e : Posted w c (empty P A) R M 0 B₀ := Posted.empty fun _ _ v => v
  have t := LocalStep.over (T := T) (R := R) g cl h v dim bounded K (r := 1) (by decide) (by omega)
    j (by omega) (Base.same P) _ M B₀ 0 (fun _ => le_rfl) (fun _ => le_rfl) e
  rw [Nat.zero_add] at t
  refine t.rename id (fun _ x a => ⟨a,pos x,fun y _ l =>
    ((pos y).not_ge (Nat.lt_one_iff.mp l).le).elim⟩) (fun _ _ _ => le_rfl) ?_
  exact fun _ _ _ _ _ h => h

theorem LocalStep.priced (g : T.gap R) (cl : T.Closed D) (h : LocalStep T D R M w c K B₀ C)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top)
    (bounded : ∀ x, T.level x ≤ K) (pos : ∀ x, 0 < T.level x) :
    Priced D R (w.start + κo (w.top+4)) M (w.setup c (C.iter K).steps)
      ((C.iter K).gain.times B₀) :=
  (LocalStep.all (T := T) (R := R) g cl h v dim bounded pos).enlarge (w.before _).le le_rfl

#print axioms LocalStep.all
#print axioms LocalStep.priced

end
end SCG.Hardy
