import SCGFinite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

/-! Add independent edges and isolated vertices to the star representation.
The stars keep track of isolated vertices of the original graph as well. -/
abbrev Live (V : Type) (a : ℕ) := Graph.Star V ⊕ (Fin a × Bool)
abbrev Pad (V : Type) (a b : ℕ) := Live V a ⊕ Fin b

variable {V W X : Type} {G : Graph V} {H : Graph W} {a b c d : ℕ}

def inc (a b : ℕ) (v : Graph.Star V) : Pad V a b := .inl (.inl v)
def loc (a b : ℕ) (p : Dart (Graph.Star V)) : Dart (Pad V a b) := (inc a b p.1,p.2)
theorem inc_inj : Function.Injective (inc (V := V) a b) :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
theorem loc_inj : Function.Injective (loc (V := V) a b) :=
  fun _ _ h => Prod.ext (inc_inj (congrArg Prod.fst h)) (congrArg (fun p : Dart (Pad V a b) => p.2) h)

def padMate (G : Graph V) (a b : ℕ) : Dart (Pad V a b) → Dart (Pad V a b)
  | (.inl (.inl v),i) => loc a b (G.star.mate (v,i))
  | (.inl (.inr (e,t)),i) => if i = 0 then (.inl (.inr (e,!t)),i)
    else (.inl (.inr (e,t)),i)
  | (.inr v,i) => (.inr v,i)

def padded (G : Graph V) (a b : ℕ) : Graph (Pad V a b) where
  mate := padMate G a b
  flip := by
    rintro ⟨(v|⟨e,t⟩)|u,i⟩
    · change loc a b (G.star.mate (G.star.mate (v,i))) = _
      rw [Graph.flip_flip]
      rfl
    · by_cases h : i = 0 <;> simp [padMate,h]
    rfl

theorem locate (G : Graph V) (p : Dart (Graph.Star V)) :
    (padded G a b).mate (loc a b p) = loc a b (G.star.mate p) := rfl

theorem used_loc (p : Dart (Graph.Star V)) :
    (padded G a b).Used (loc a b p) ↔ G.star.Used p := by
  rw [Used,locate,loc_inj.ne_iff]
  rfl

theorem edge_used (e : Fin a) (t : Bool) (i : Slot) :
    (padded G a b).Used (.inl (.inr (e,t)),i) ↔ i = 0 := by
  cases t <;> by_cases h : i = 0 <;> simp [Used,padded,padMate,h]

theorem isolated (z : Fin b) (i : Slot) :
    ¬(padded G a b).Used (.inr z,i) := fun h => h rfl

theorem pad_simple (G : Graph V) (a b : ℕ) : (padded G a b).Simple := by
  constructor
  · rintro ⟨(v|⟨e,t⟩)|z,i⟩ h
    · exact fun eq => G.simple_star.noLoop (v,i) ((used_loc _).mp h) (inc_inj eq)
    · obtain rfl := (edge_used _ _ _).mp h
      cases t <;> simp [padded,padMate]
    exact (isolated _ _ h).elim
  rintro ((v|⟨e,t⟩)|z) i j h k eq
  · exact G.simple_star.noParallel v i j ((used_loc _).mp h) ((used_loc _).mp k) (inc_inj eq)
  · exact ((edge_used _ _ _).mp h).trans ((edge_used _ _ _).mp k).symm
  exact (isolated _ _ h).elim

def includeStar (G : Graph V) (a b : ℕ) : Routing G.star (padded G a b) (inc a b) where
  inj := inc_inj
  arc q p := q = loc a b p ∧ G.star.Used p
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

theorem hub_only {w : Pad W c d} (h : (padded H c d).CubicAt w) :
    ∃ v, w = inc c d (hub v) := by
  rcases w with (v|⟨e,t⟩)|z
  · have q : H.star.CubicAt v := fun i => (used_loc (v,i)).mp (h i)
    exact ⟨_,congrArg (inc c d) (H.hub_of_cubic v q).symm⟩
  · exact ((by decide : (1 : Slot) ≠ 0) ((edge_used _ _ _).mp (h 1))).elim
  exact (isolated _ _ (h 0)).elim

def pull {f : V → Graph.Star W} (u : Routing G (padded H c d) (inc c d ∘ f)) :
    Routing G H.star f where
  inj := fun _ _ h => u.inj (congrArg (inc c d) h)
  arc q p := u.arc (loc c d q) p
  used := fun h => ⟨(used_loc _).mp (u.used h).1,(u.used h).2⟩
  unique := fun h k => u.unique h k
  distinct := fun h k => u.distinct h k
  reverse := fun h => u.reverse h
  branch := u.branch
  turn := by
    rintro w i p m h
    apply u.turn _ h
    rintro ⟨v,e⟩
    exact m ⟨v,inc_inj e⟩

theorem pad_reflects (h : (padded G a b).Top (padded H c d)) : G.Top H := by
  obtain ⟨g,⟨u⟩⟩ := h
  let q := (includeStar G a b).comp u
  choose f hf using fun v => hub_only (q.cubic _ (G.cubic_hub v))
  have e : (g ∘ inc a b) ∘ hub = inc c d ∘ (hub ∘ f) := funext hf
  have t := G.lift.comp q
  rw [e] at t
  exact ⟨f,⟨(pull t).compress⟩⟩

theorem live (v : Live V a) : ∃ i, (padded G a b).Used (.inl v,i) := by
  rcases v with ⟨v,_ | i⟩|⟨e,t⟩
  · exact ⟨0,(used_loc (hub v,0)).mpr (G.cubic_hub v _)⟩
  · exact ⟨0,(used_loc (back (v,i))).mpr (G.used_back _)⟩
  exact ⟨0,(edge_used ..).mpr rfl⟩

theorem live_card (V : Type) [Fintype V] (a : ℕ) :
    Fintype.card (Live V a) = 4*Fintype.card V + 2*a := by
  simp [Live,Graph.Star,Slot,Nat.mul_comm]

theorem pad_card (V : Type) [Fintype V] (a b : ℕ) :
    Fintype.card (Pad V a b) = 4*Fintype.card V + 2*a + b := by
  unfold Pad
  rw [Fintype.card_sum,live_card,Fintype.card_fin]

theorem compare_pad [Fintype V] (h : (padded G a b).Top (padded G c d)) :
    a < c ∨ a = c ∧ b ≤ d := by
  obtain ⟨f,⟨u⟩⟩ := h
  have yes (v : Live V a) : ∃ w : Live V c, f (.inl v) = Sum.inl w := by
    obtain ⟨i,hi⟩ := live (G := G) (b := b) v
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

def tag (x : Code) (a b : ℕ) : SimpleCode :=
  ⟨code (padded x.2 a b),(pad_simple ..).rename _⟩

theorem tag_size (x : Code) (a b : ℕ) : (tag x a b).val.1 = 4*x.1 + 2*a + b := by
  change Fintype.card (Pad (Fin x.1) a b) = _
  rw [pad_card,Fintype.card_fin]

theorem tag_reflect {x y : Code} (h : simple (tag x a b) (tag y c d)) : subcubic x y :=
  pad_reflects ((code_iff _ _).mp h)

theorem tag_self {x : Code} (h : simple (tag x a b) (tag x c d)) :
    a < c ∨ a = c ∧ b ≤ d :=
  compare_pad ((code_iff _ _).mp h)

#print axioms tag_reflect
#print axioms tag_self
#print axioms tag_size

end
end SCG.Hardy
