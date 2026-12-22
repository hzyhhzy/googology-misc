import HardyGM.Tariff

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

theorem Posted.mix (v : Shown Q N w.start c) (dim : k ≤ w.top) (a : A → Prop)
    (y : Rooted Y R N (Record.rates L)) (z : Posted w c Z R N i L) :
    Posted w c (Family.merge a Y Z) R N (i+1) (Tariff.pack.times L) := by
  apply Posted.merge v dim (y.posted w c i) z a
  · exact fun x => Tariff.pack_room L x
  exact fun x => (Nat.add_le_add_left (show 5 ≤ 6 by decide) _).trans
    (Tariff.pack_room L x)

theorem Posted.bundle (v : Shown Q N w.start c) (dim : k ≤ w.top) (a : A → Prop)
    (z : Posted w c Z R N i (Tariff.pack.times L))
    (u : Posted w c V R N (i+H.steps) (H.gain.times (Tariff.pack.times L))) :
    Posted w c (Family.merge a Z V) R N (i+H.steps+1) (H.wrap.times L) :=
  Posted.merge v dim (Posted.up z (Nat.le_add_right ..)) u a
    (H.pack_wrap L) (H.wrap_room L)

theorem Margin.stratum (ih : Margin T D R M w c (r+1) B₀ H)
    (g : T.gap R) (cl : T.Closed D) (h : LocalStep T D R M w c K B₀ C)
    (v : Shown P M w.start c) (dim : j+K ≤ w.top)
    (l : 0 < r) (u : r ≤ K) (p : k < j+r) (q : Base P Q)
    (cost : ∀ s, M (q.atP s) ≤ N s) (base : ∀ x, B₀ x ≤ L x)
    (z : Posted w c Z R N i L) :
    Posted w c (T.stratum D q r Z) R N (i+(H.row C).steps) ((H.row C).gain.times L) := by
  let t := relParts (T := T) (R := R) g cl q r Z
  let F := H.assembly C
  let B := F.after.times L
  let m := i+1+H.steps+1+C.steps
  have dz : Posted w c Z R N i B := Posted.grow z le_rfl (F.after.covers L)
  have d : k+1 ≤ w.top := by omega
  suffices rule : Freight t (w.step m) N (w.setup c m) B
      (F.times (F.before.times L)) by
    have a := Posted.minimal (v.pull q cost) (show k ≤ w.top by omega) rule
      (F.enough L t (fun _ => rfl) (fun _ _ e => F.saving L e.1))
    exact Posted.up a (by change m+1 ≤ i+(1+H.steps+1+C.steps+1); unfold m;omega)
  intro V e Y N' proj _ _ y _
  let low := Family.merge (fun x => T.level x = r) Y (Z.pull e)
  let high := T.sectionAt D (q.thenBase e) (r+1) low
  let U := Family.merge (fun x => T.level x ≤ r) low high
  have cost' : ∀ s, M ((q.thenBase e).atP s) ≤ N' s := fun s => (cost _).trans (proj s)
  have v' := v.pull (q.thenBase e) cost'
  have lo : Posted w c low R N' (i+1) (Tariff.pack.times B) :=
    Posted.mix v' d _ y (dz.pull e proj)
  have hi := ih _ (by omega) (q.thenBase e) low N' _ _ cost'
    (fun x => (base x).trans ((F.after.covers L x).trans (Tariff.pack.covers B x))) lo
  have both : Posted w c U R N' (i+1+H.steps+1) (H.wrap.times B) :=
    Posted.bundle (H := H) v' d _ lo hi
  have light : Rooted Y R N' (H.wrap.times B) := by
    apply y.more
    exact fun x => (Nat.add_le_add_left (show 1 ≤ 5 by decide) _).trans (H.wrap_width B x)
  change Posted w c _ _ N' m ((C.gain.times H.wrap).times (F.before.times L))
  rw [Flow.assoc]
  refine h r l u p (q.thenBase e) _ U Y N' _ _ _ cost' ?_ ?_ both light
    (fun _ _ a => a.1.1.1) (fun _ _ a => a.1.2) ?_ ?_
  · exact fun x => (base x).trans ((F.before.covers L x).trans (H.wrap.covers _ x))
  · exact fun x y e => Nat.mul_le_mul (H.wrap.mono e) (F.edge L e)
  · intro s x a t' e
    rcases lt_trichotomy (T.level t') r with d|d|d
    · exact Family.merge_left d.le (Family.merge_right d.ne (a.1.1.2.2 t' (.one e) d))
    · exact Family.merge_left d.le (Family.merge_left d (a.2 t' ⟨.one e,a.1.2,d⟩))
    refine Family.merge_right (not_le.mpr d) ⟨cl a.1.1.1 e,d,?_⟩
    intro v' q m
    have path : T.Path r x v' := .more e d.le (q.mono (Nat.le_succ _))
    rcases (Nat.le_of_lt_succ m).eq_or_lt with eq|lt
    · exact Family.merge_left eq (a.2 v' ⟨path,a.1.2,eq⟩)
    exact Family.merge_right lt.ne (a.1.1.2.2 v' path lt)
  exact fun _ _ a _ e d => a.2 _ ⟨.one e,a.1.2,d⟩

#print axioms Margin.stratum

end
end SCG.Hardy
