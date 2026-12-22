import HardyStratum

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

variable {T : Layers A} {p K i : ℕ} {b : Allowance} {L : Envelope}
  {U W Y Z : Family Q A} {N : Q.Pt → ℕ}

variable {H C : Profile}
open Upper.Layers

theorem HoldsAt.lower (ih : HoldsAt T D R M (r+1) p b H)
    (g : T.gap R) (c : T.Closed D) (h : RuleAt T D R M K p b C)
    (dim : j+K ≤ b.limit) (l : 0 < r) (w : r ≤ K) :
    HoldsAt T D R M r p b (H.lower C) := by
  intro k u Q f Z N L i cost z
  let F := (H.stratum C).gain
  let B := F.scale L p
  let a := i+(H.stratum C).steps
  have d : k ≤ b.limit := by omega
  have t : AtStage (T.stratum D f r Z) R N b a (chargeAt T.size B) :=
    ih.stratum g c h dim l w u f cost z
  have dz : AtStage Z R N b a (chargeAt T.size B) :=
    AtStage.later (AtStage.inherited z) (Nat.le_add_right ..)
  let low := Family.merge (fun x => T.level x = r) (T.stratum D f r Z) Z
  have lo : AtStage low R N b (a+1) (chargeAt T.size (Profile.pack.scale B p)) := by
    apply AtStage.merge d t dz
    all_goals
      exact fun x => (Nat.add_le_add_left (show 5 ≤ 6 by decide) _).trans
        (Profile.pack_room B p (T.size x+1))
  have hi := ih k (by omega) f low N _ _ cost lo
  change AtStage _ _ _ _ (i+((H.stratum C).steps+1+H.steps+1))
    (chargeAt T.size ((H.wrap.mul F).scale L p))
  rw [Amplifier.scaling]
  have small := AtStage.later t (show a ≤ a+1+H.steps by omega)
  apply AtStage.later (i := a+1+H.steps+1) _ (by unfold a; omega)
  refine AtStage.split d small hi (fun x => T.level x = r)
    (fun _ x h e => ⟨⟨h,e⟩,H.wrap_width B p (T.size x+1)⟩) ?_
  intro s x y m
  refine ⟨⟨y.1,lt_of_le_of_ne y.2.1 (Ne.symm m),?_⟩,H.wrap_room B p (T.size x+1)⟩
  intro v q z
  have path := q.mono (Nat.le_succ r)
  rcases (Nat.le_of_lt_succ z).eq_or_lt with eq|lt
  · exact Family.merge_left eq ⟨⟨c.path y.1 path,eq.ge,fun _ q i =>
      y.2.2 _ (path.trans eq.ge q) i⟩,eq⟩
  exact Family.merge_right lt.ne (y.2.2 v path lt)

def Profile.iter (C : Profile) : ℕ → Profile
  | 0 => Profile.none
  | k+1 => (C.iter k).lower C

theorem RuleAt.over (g : T.gap R) (c : T.Closed D) (h : RuleAt T D R M K p b C)
    (dim : j+K ≤ b.limit) (bounded : ∀ x, T.level x ≤ K) (k : ℕ)
    (l : 0 < r) (w : r+k = K+1) :
    HoldsAt T D R M r p b (C.iter k) := by
  induction k generalizing r with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _
    apply Tiered.empty
    exact fun _ x a => (show ¬r ≤ K by omega) (a.2.1.trans (bounded x))
  | succ k ih =>
    exact (ih (r := r+1) (by omega) (by omega)).lower g c h dim l (by omega)

theorem RuleAt.fixed (g : T.gap R) (c : T.Closed D) (h : RuleAt T D R M K p b C)
    (dim : j+K ≤ b.limit) (bounded : ∀ x, T.level x ≤ K) (pos : ∀ x, 0 < T.level x) :
    AtStage D R M b (i+(C.iter K).steps)
      (chargeAt T.size ((C.iter K).gain.scale L p)) := by
  have e : AtStage (empty P A) R M b i (chargeAt T.size L) := Tiered.empty fun _ _ v => v
  have t := RuleAt.over (T := T) (R := R) g c h dim bounded K (r := 1) (by decide) (by omega)
    j (by omega) (Base.same P) _ M L i (fun _ => le_rfl) e
  refine t.rename id (fun _ x a => ⟨a,pos x,fun y _ l =>
    ((pos y).not_ge (Nat.lt_one_iff.mp l).le).elim⟩) (fun _ _ _ => le_rfl) ?_
  exact fun _ _ _ _ _ h => h

#print axioms HoldsAt.lower
#print axioms RuleAt.fixed

end
end SCG.Hardy
