import HardyAccount

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
open Upper.Parts
variable {T : Parts D R} {v w : List (A × O)}
variable {g : A → ℕ}

namespace Account

variable (q : Account T γ M f g)
def lower := Sized D R (fee γ j) M f q.h.pt (raw q.h.log) q.endRank (q.d+4)

theorem advance (u : Enough T f g)
    (ih : ∀ r : Account T γ M f g, r.value < q.value → r.lower)
    (ext : P.ext q.h.pt s) (x : A) (on : D.on s x) (fresh : Fresh R (raw q.h.log) x) :
    ∃ b < ψ j (q.h.time + bill j q.value (T.size x+1)),
      Sized D R (fee γ j) M f s (x::raw q.h.log) b (q.price s x) := by
  have subs : q.Allows s x := by
    intro y p
    have fr : Fresh R (raw q.h.log) y := fun z e v => fresh z e (T.inherits v p)
    obtain ⟨b,r,v⟩ := advance u ih ext y (T.on on p) fr
    exact ⟨b,r.trans_le (q.scale.grow (Nat.succ_le_of_lt (T.drop p))),
      v.more (q.smaller u _ p)⟩
  obtain ⟨r,l,p,w,h,c⟩ := q.replace u ext on fresh subs
  have up : r.endRank < ψ j (q.h.time + bill j q.value (T.size x+1)) := by
    have sc := r.scale
    unfold endRank
    rw [w] at sc ⊢
    exact sc.next l
  have v := ih r l
  unfold lower at v
  rw [p,h] at v
  exact ⟨_,up,v.more c⟩
termination_by T.size x
decreasing_by exact T.drop p

theorem carry (u : Enough T f g) (q : Account T γ M f g) : q.lower := by
  refine Sized.mk q.scale.finish.bound (Short.total q.scale q.ready.size q.time q.level) ?_
  intro s x e a p
  have ih : ∀ r : Account T γ M f g, r.value < q.value → r.lower := fun r _ => carry u r
  obtain ⟨b,l,v⟩ := q.advance u ih e x a p
  exact ⟨b,l.trans (q.scale.item _),v⟩
termination_by q.value
decreasing_by assumption

end Account

def QuantRule (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (c : ℕ) (f g : A → ℕ) : Prop :=
  ∀ {Q : Frame (j+1)} (q : Base P Q) (Y : Family Q A) (N : Q.Pt → ℕ),
    (∀ s, M (q.atP s) ≤ N s) → (∀ s, j+2 ≤ N s) →
    (∀ s x, Y.on s x → D.on (q.atP s) x) →
    Priced Y R Λ N 0 (Record.rates f) → Priced (T.assembled q Y) R γ N c g

theorem quant_minimal (r : QuantRule T γ M k f g) (u : Enough T f g)
    (l : Λ ≤ γ) (c : Hull Λ ∅ γ) (b : Short n γ) :
    Priced D R (fee γ j) M (n+j+k+7) f := by
  have a := r (Record.project T γ M f) (Record.parts T γ M f) Record.amount
    (fun h => h.frame_le) (fun h => h.level)
    (fun h x e => History.on (h := h.toHistory) e)
    (Record.parts_priced T γ M f)
  intro s
  let z : T.History γ := ⟨s,[],_,Window.initial l c,Live.nil _,trivial⟩
  let h : Record T γ M f :=
    ⟨z,M s+n+j+3,show M s ≤ _ by omega,by omega,
      b.add_one.more (by omega),trivial⟩
  obtain ⟨v,p,t⟩ := a h
  let q : Account T γ M f g := ⟨h,v,h.budget+k,Nat.le_add_right ..,p,t⟩
  have e := Account.carry u q
  refine ⟨q.endRank,ψ_small _ _,e.more ?_⟩
  change M s+n+j+3+k+4 ≤ M s+(n+j+k+7)
  omega

#print axioms Account.carry
#print axioms quant_minimal

end
end SCG.Hardy
