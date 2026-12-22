import HardyBatch
import SCGTorso

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Graph
namespace Start

/-- For a full simple starting graph we can attach independent edges
and isolated vertices directly. The original cost is paid only once. -/
abbrev Live (V : Type) (a : ℕ) := V ⊕ (Fin a × Bool)
abbrev Pad (V : Type) (a b : ℕ) := Live V a ⊕ Fin b

variable {V W X : Type} {G : Graph V} {H : Graph W} {a b c d : ℕ}

def inc (a b : ℕ) (v : V) : Pad V a b := .inl (.inl v)
def loc (a b : ℕ) (p : Dart (V)) : Dart (Pad V a b) := (inc a b p.1,p.2)
theorem inc_inj : Function.Injective (inc (V := V) a b) :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
theorem loc_inj : Function.Injective (loc (V := V) a b) :=
  fun _ _ h => Prod.ext (inc_inj (congrArg Prod.fst h)) (congrArg (fun p : Dart (Pad V a b) => p.2) h)

def padMate (G : Graph V) (a b : ℕ) : Dart (Pad V a b) → Dart (Pad V a b)
  | (.inl (.inl v),i) => loc a b (G.mate (v,i))
  | (.inl (.inr (e,t)),i) => if i = 0 then (.inl (.inr (e,!t)),i)
    else (.inl (.inr (e,t)),i)
  | (.inr v,i) => (.inr v,i)

def padded (G : Graph V) (a b : ℕ) : Graph (Pad V a b) where
  mate := padMate G a b
  flip := by
    rintro ⟨(v|⟨e,t⟩)|u,i⟩
    · change loc a b (G.mate (G.mate (v,i))) = _
      rw [Graph.flip_flip]
      rfl
    · by_cases h : i = 0 <;> simp [padMate,h]
    rfl

theorem locate (G : Graph V) (p : Dart (V)) :
    (padded G a b).mate (loc a b p) = loc a b (G.mate p) := rfl

theorem used_loc (p : Dart (V)) :
    (padded G a b).Used (loc a b p) ↔ G.Used p := by
  rw [Used,locate,loc_inj.ne_iff]
  rfl

theorem edge_used (e : Fin a) (t : Bool) (i : Slot) :
    (padded G a b).Used (.inl (.inr (e,t)),i) ↔ i = 0 := by
  cases t <;> by_cases h : i = 0 <;> simp [Used,padded,padMate,h]

theorem isolated (z : Fin b) (i : Slot) :
    ¬(padded G a b).Used (.inr z,i) := fun h => h rfl

theorem pad_simple (hs : G.Simple) (a b : ℕ) : (padded G a b).Simple := by
  constructor
  · rintro ⟨(v|⟨e,t⟩)|z,i⟩ h
    · exact fun eq => hs.noLoop (v,i) ((used_loc _).mp h) (inc_inj eq)
    · obtain rfl := (edge_used _ _ _).mp h
      cases t <;> simp [padded,padMate]
    exact (isolated _ _ h).elim
  rintro ((v|⟨e,t⟩)|z) i j h k eq
  · exact hs.noParallel v i j ((used_loc _).mp h) ((used_loc _).mp k) (inc_inj eq)
  · exact ((edge_used _ _ _).mp h).trans ((edge_used _ _ _).mp k).symm
  exact (isolated _ _ h).elim

def inclusion (G : Graph V) (a b : ℕ) : Routing G (padded G a b) (inc a b) where
  inj := inc_inj
  arc q p := q = loc a b p ∧ G.Used p
  used := by rintro _ _ ⟨rfl,h⟩; exact ⟨(used_loc _).mpr h,h⟩
  unique := by rintro _ _ _ ⟨rfl,_⟩ ⟨k,_⟩; exact loc_inj k
  distinct := by rintro _ _ _ _ ⟨h,_⟩ ⟨k,_⟩; exact congrArg Prod.snd (h.trans k.symm)
  reverse := by rintro _ _ ⟨rfl,h⟩; exact ⟨locate ..,(used_mate ..).mpr h⟩
  branch := by
    intro v p
    constructor
    · rintro ⟨j,h,u⟩
      exact ⟨inc_inj (congrArg Prod.fst h.symm),u⟩
    rintro ⟨rfl,u⟩
    exact ⟨_,rfl,u⟩
  turn := by
    rintro w i p k ⟨h,_⟩
    exact (k ⟨p.1,congrArg Prod.fst h.symm⟩).elim

theorem live (h : G.Full) (v : Live V a) : ∃ i, (padded G a b).Used (.inl v,i) := by
  rcases v with v|⟨e,t⟩
  · exact ⟨0,(used_loc (v,0)).mpr (h.used _)⟩
  exact ⟨0,(edge_used ..).mpr rfl⟩

theorem live_card (V : Type) [Fintype V] (a : ℕ) :
    Fintype.card (Live V a) = Fintype.card V + 2*a := by
  simp [Live,Nat.mul_comm]

theorem pad_card (V : Type) [Fintype V] (a b : ℕ) :
    Fintype.card (Pad V a b) = Fintype.card V + 2*a + b := by
  unfold Pad
  rw [Fintype.card_sum,live_card,Fintype.card_fin]

theorem compare_pad [Fintype V] (hs : G.Full) (h : (padded G a b).Top (padded G c d)) :
    a < c ∨ a = c ∧ b ≤ d := by
  obtain ⟨f,⟨u⟩⟩ := h
  have yes (v : Live V a) : ∃ w : Live V c, f (.inl v) = Sum.inl w := by
    obtain ⟨i,hi⟩ := live (b := b) hs v
    obtain ⟨j,hj⟩ := (u.branch (.inl v) (.inl v,i)).mpr ⟨rfl,hi⟩
    have g := (u.used hj).1
    cases e : f (.inl v) with
    | inl w => exact ⟨w,rfl⟩
    | inr z => rw [e] at g; exact (isolated _ _ g).elim
  choose k hk using yes
  have j : Function.Injective k := by
    intro v w t
    exact Sum.inl.inj (u.inj ((hk v).trans ((congrArg Sum.inl t).trans (hk w).symm)))
  have g := Fintype.card_le_of_injective k j
  have v := Fintype.card_le_of_injective f u.inj
  rw [live_card,live_card] at g
  rw [pad_card,pad_card] at v
  omega


def tag [Fintype V] (hs : G.Simple) (a b : ℕ) : SimpleCode :=
  ⟨code (padded G a b),(pad_simple hs a b).rename _⟩

theorem tag_size [Fintype V] (hs : G.Simple) (a b : ℕ) :
    cost (tag hs a b) = Fintype.card V + 2*a + b := pad_card V _ _

theorem tag_self [Fintype V] (hs : G.Simple) (u : G.Full)
    (h : simple (tag hs a b) (tag hs c d)) : a < c ∨ a = c ∧ b ≤ d :=
  compare_pad u ((code_iff _ _).mp h)

theorem core [Fintype V] (hs : G.Simple) (a b : ℕ) : G.Top (tag hs a b).val.2 :=
  Top.trans (show G.Top (padded G a b) from ⟨_,⟨inclusion G a b⟩⟩) (top_rename _ _)

#print axioms tag_self
#print axioms core

end Start
end
end SCG.Hardy
