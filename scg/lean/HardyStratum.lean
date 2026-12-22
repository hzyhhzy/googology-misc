import HardyProfile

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

theorem AtStage.inherited {F : Amplifier} (h : AtStage Z R N b i (chargeAt T.size L)) :
    AtStage Z R N b i (chargeAt T.size (F.scale L p)) :=
  Tiered.mono h le_rfl le_rfl (fun x => F.large L p (T.size x+1))

theorem AtStage.mix (dim : k ≤ b.limit) (a : A → Prop)
    (y : Rooted Y R N (Record.rates (chargeAt T.size L)))
    (z : AtStage Z R N b i (chargeAt T.size L)) :
    AtStage (Family.merge a Y Z) R N b (i+1) (chargeAt T.size (Profile.pack.scale L p)) := by
  have t : AtStage Y R N b i (Record.rates (chargeAt T.size L)) :=
    y.priced.relax (Nat.zero_le _) (budget_large _) (fun _ => le_rfl) (fun _ => le_rfl)
  apply AtStage.merge dim t z a
  · exact fun x => Profile.pack_room L p (T.size x+1)
  exact fun x => (Nat.add_le_add_left (show 5 ≤ 6 by decide) _).trans
    (Profile.pack_room L p (T.size x+1))

theorem AtStage.bundle (dim : k ≤ b.limit) (a : A → Prop)
    (t : AtStage W R N b i (chargeAt T.size (Profile.pack.scale L p)))
    (u : AtStage U R N b (i+H.steps)
      (chargeAt T.size (H.gain.scale (Profile.pack.scale L p) p))) :
    AtStage (Family.merge a W U) R N b (i+H.steps+1)
      (chargeAt T.size (H.wrap.scale L p)) :=
  AtStage.merge dim (AtStage.later t (Nat.le_add_right ..)) u a
    (fun x => H.pack_wrap L p (T.size x+1)) (fun x => H.wrap_room L p (T.size x+1))

theorem HoldsAt.stratum (ih : HoldsAt T D R M (r+1) p b H)
    (g : T.gap R) (c : T.Closed D) (h : RuleAt T D R M K p b C)
    (dim : j+K ≤ b.limit) (l : 0 < r) (w : r ≤ K) (u : k < j+r) (f : Base P Q)
    (cost : ∀ s, M (f.atP s) ≤ N s)
    (z : AtStage Z R N b i (chargeAt T.size L)) :
    AtStage (T.stratum D f r Z) R N b (i+(H.stratum C).steps)
      (chargeAt T.size ((H.stratum C).gain.scale L p)) := by
  let t := relParts (T := T) (R := R) g c f r Z
  let F := H.assembly C
  let B := F.ramp.scale L p
  have dz : AtStage Z R N b i (chargeAt T.size B) := AtStage.inherited z
  have d : k+1 ≤ b.limit := by omega
  suffices rule : LiveRule t (budget (b.layer (i+1+H.steps+1+C.steps))) N
      (b.setup (i+1+H.steps+1+C.steps)) (chargeAt t.size B)
      (payAt t.size (F.scale B p)) by
    have a := AtStage.minimal F L p (show k ≤ b.limit by omega) t rule
    exact AtStage.later a (by change _ ≤ i+(1+H.steps+1+C.steps+1); omega)
  intro V e Y N' proj _ _ y
  let low := Family.merge (fun x => T.level x = r) Y (Z.pull e)
  let high := T.sectionAt D (f.thenBase e) (r+1) low
  let W := Family.merge (fun x => T.level x ≤ r) low high
  have lo : AtStage low R N' b (i+1) (chargeAt T.size (Profile.pack.scale B p)) :=
    AtStage.mix (T := T) d _ y (dz.pull e proj)
  have cost' : ∀ s, M ((f.thenBase e).atP s) ≤ N' s :=
    fun s => (cost _).trans (proj s)
  have hi := ih _ (by omega) (f.thenBase e) low N' _ _ cost' lo
  have both : AtStage W R N' b (i+1+H.steps+1) (chargeAt T.size (H.wrap.scale B p)) :=
    AtStage.bundle (T := T) (H := H) d _ lo hi
  have light : Rooted Y R N' (chargeAt T.size (H.wrap.scale B p)) := by
    apply y.more
    exact fun x => (Nat.add_le_add_left (show 1 ≤ 5 by decide) _).trans
      (H.wrap_width B p (T.size x+1))
  change AtStage _ _ _ _ _ (payAt T.size ((C.gain.mul H.wrap).scale B p))
  rw [Amplifier.scaling]
  refine h r l w u (f.thenBase e) _ W Y N' _ _ cost' both light
    (fun _ _ a => a.1.1.1) (fun _ _ a => a.1.2) ?_ ?_
  · intro s x a v e
    rcases lt_trichotomy (T.level v) r with d|d|d
    · exact Family.merge_left d.le (Family.merge_right d.ne (a.1.1.2.2 v (.one e) d))
    · exact Family.merge_left d.le (Family.merge_left d (a.2 v ⟨.one e,a.1.2,d⟩))
    refine Family.merge_right (not_le.mpr d) ⟨c a.1.1.1 e,d,?_⟩
    intro v' q m
    have path : T.Path r x v' := .more e d.le (q.mono (Nat.le_succ _))
    rcases (Nat.le_of_lt_succ m).eq_or_lt with eq|lt
    · exact Family.merge_left eq (a.2 v' ⟨path,a.1.2,eq⟩)
    exact Family.merge_right lt.ne (a.1.1.2.2 v' path lt)
  · intro s x a v e d
    exact a.2 v ⟨.one e,a.1.2,d⟩

#print axioms HoldsAt.stratum

end
end SCG.Hardy
