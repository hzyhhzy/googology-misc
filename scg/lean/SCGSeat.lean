import SCGBands

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
/-- Insert one new trivalent vertex into each selected edge.
The remaining dart of a new vertex is unfilled. -/
structure Seat (G : Graph V) (T : Type) where
  reg : G.Full
  edge : T → Bool → Dart V
  flip : ∀ i b, G.mate (edge i b) = edge i (!b)
  sep : ∀ {i j b c}, (edge i b).1 = (edge j c).1 → i = j ∧ b = c

namespace Seat
variable {T : Type} {P : Seat G T} {p q : Dart V} {i j : T} {b c : Bool}
abbrev Pt (_P : Seat G T) := V ⊕ T

def old (P : Seat G T) (p : Dart V) : Dart P.Pt := (.inl p.1,p.2)
def socket (P : Seat G T) (i : T) : Dart P.Pt := (.inr i,2)
def endAt (P : Seat G T) (i : T) (b : Bool) : Dart P.Pt := (.inr i,if b then 1 else 0)

theorem old_inj (P : Seat G T) : Function.Injective P.old := by
  rintro ⟨x,k⟩ ⟨y,l⟩ h
  simpa [old] using h

theorem end_inj (e : P.endAt i b = P.endAt j c) : i = j ∧ b = c := by
  cases b <;> cases c <;> simp_all [endAt]

theorem edge_inj (e : P.edge i b = P.edge j c) : i = j ∧ b = c :=
  P.sep (congrArg Prod.fst e)

def Free (P : Seat G T) (p : Dart V) : Prop := ∀ i b, p ≠ P.edge i b

theorem Free.turn (h : P.Free p) : P.Free (G.mate p) := by
  intro i b e
  have k := congrArg G.mate e
  rw [flip_flip,P.flip] at k
  exact h _ _ k

def onOld (P : Seat G T) (p : Dart V) : Dart P.Pt :=
  if e : ∃ z : T × Bool, p = P.edge z.1 z.2 then
    P.endAt e.choose.1 e.choose.2
  else P.old (G.mate p)

def mate (P : Seat G T) : Dart P.Pt → Dart P.Pt
  | (.inl v,k) => P.onOld (v,k)
  | (.inr i,k) => if k = 2 then P.socket i else P.old (P.edge i (decide (k = 1)))

theorem normal (h : P.Free p) : P.mate (P.old p) = P.old (G.mate p) := by
  change P.onOld p = _
  exact dif_neg (by rintro ⟨z,e⟩; exact h _ _ e)

@[simp] theorem special (P : Seat G T) (i : T) (b : Bool) :
    P.mate (P.old (P.edge i b)) = P.endAt i b := by
  have e : ∃ z : T × Bool, P.edge i b = P.edge z.1 z.2 := ⟨(i,b),rfl⟩
  change P.onOld _ = _
  rw [onOld,dif_pos e]
  obtain ⟨x,y⟩ := edge_inj e.choose_spec
  rw [← x,← y]

@[simp] theorem entry (P : Seat G T) (i : T) (b : Bool) :
    P.mate (P.endAt i b) = P.old (P.edge i b) := by cases b <;> rfl

@[simp] theorem hole (P : Seat G T) (i : T) : P.mate (P.socket i) = P.socket i := rfl

theorem cases_dart (P : Seat G T) (q : Dart P.Pt) :
    (∃ p, P.Free p ∧ q = P.old p) ∨ (∃ i b, q = P.old (P.edge i b)) ∨
      (∃ i b, q = P.endAt i b) ∨ (∃ i, q = P.socket i) := by
  rcases q with ⟨v|i,k⟩
  · by_cases h : P.Free (v,k)
    · exact Or.inl ⟨_,h,rfl⟩
    unfold Free at h
    push Not at h
    obtain ⟨i,b,e⟩ := h
    exact Or.inr (Or.inl ⟨i,b,congrArg P.old e⟩)
  right
  right
  rcases slot_cases k with rfl|rfl|rfl
  · exact Or.inl ⟨i,false,rfl⟩
  · exact Or.inl ⟨i,true,rfl⟩
  exact Or.inr ⟨_,rfl⟩

def graph (P : Seat G T) : Graph P.Pt where
  mate := P.mate
  flip := by
    intro q
    rcases P.cases_dart q with ⟨p,h,rfl⟩|⟨i,b,rfl⟩|⟨i,b,rfl⟩|⟨i,rfl⟩
    · rw [normal h,normal h.turn,flip_flip]
    all_goals simp

theorem used (P : Seat G T) (q : Dart P.Pt) : ¬P.graph.Used q ↔ ∃ i, q = P.socket i := by
  constructor
  · intro no
    rcases P.cases_dart q with ⟨p,h,rfl⟩|⟨i,b,rfl⟩|⟨i,b,rfl⟩|⟨i,rfl⟩
    · exact (no (fun e => P.reg.used p (P.old_inj ((normal h).symm.trans e)))).elim
    · apply (no _).elim
      change P.mate (P.old (P.edge i b)) ≠ P.old (P.edge i b)
      rw [P.special]
      simp [endAt,old]
    · apply (no _).elim
      change P.mate (P.endAt i b) ≠ P.endAt i b
      rw [P.entry]
      simp [endAt,old]
    exact ⟨_,rfl⟩
  rintro ⟨i,rfl⟩ v
  exact v rfl

#print axioms used

end Seat

end
end SCG.Graph
