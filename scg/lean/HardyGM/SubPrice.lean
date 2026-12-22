import HardyGM.ArmRate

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


open Paint.ArmCodes
variable {πL : Place χ → List S}

variable {u₀ : Credit}

def sub (rot : Pivot χ.Ω3) (πL : Place χ → List S) (X : I → Labelled χ β) (x y : I) :=
  rot.SubMatch πL (X x).place (X y).place

def SubPrice (rot : Pivot χ.Ω3) (πL : Place χ → List S) (T : Roster P (Place χ))
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) :=
  ∀ {k} {Q : Upper.Frame k} (f : Base P Q)
    {β : Type} (π : QuasiOrder β), π.IsWQO →
    ∀ {I : Type} (X : I → Labelled χ β) (D : Family Q I)
    {N : Q.Pt → ℕ} {w : Lane} {c i : ℕ} {Y : Family Q (Stamped β)}
    {rate : Stamped β → ℕ} {time L z : I → ℕ},
    Ready F Q N w c → Active u₀ w c i → (∀ s, M (f.atP s) ≤ N s) →
    LabelBudget w c X D N i (T.pull f) π Y rate (F.initial w.top) time L z →
    Posted w c D (Records (sub rot πL X) time) N (i+F.steps) (fun x => F.gain (z x)*L x)

def subFee (F : Fare) (n : ℕ) : Fare where
  margin := max F.margin 1
  steps := max F.steps 5+1
  initial := ⟨⟨fun t => F.initial t + codeCount n,fun _ _ h => Nat.add_le_add_right (F.initial.mono h) _,
    fun _ => Nat.add_pos_left (F.initial.pos _) _⟩,F.initial.tame.add (Tame.const _)⟩
  gain := ⟨⟨fun t => max (F.gain t) (arm_tame.upper t)+8,
    fun _ _ h => Nat.add_le_add_right (max_le_max (F.gain.mono h) (arm_tame.upper.mono h)) _,
    fun _ => by omega⟩,(F.gain.tame.max arm_tame.upper.tame).add (Tame.const _)⟩

theorem SubPrice.outline (a : SubPrice rot πL T M u₀ F)
    (l : ∀ s x, T.all.on s x → Listed πL n x) :
    Places rot T M u₀ (subFee F n) := by
  intro k Q f β π r I X D N w c i Y rate time L z h act v b
  have d : k+max F.margin 1 ≤ w.top := h.room
  have t : F.initial w.top+codeCount n ≤ c := h.seed
  have u : Ready F Q N w c := ⟨h.seen,by omega,h.start,by omega⟩
  have m : LabelBudget w c X D N i (T.pull f) π Y rate (F.initial w.top) time L z :=
    ⟨b.paid,b.valid,b.place,b.used,b.pos,
      fun _ _ e => (Nat.le_add_right _ (codeCount n)).trans (b.size _ _ e),b.arms,b.clock⟩
  have p := a f π r X D u act v m
  have q := match_fee πL h.seen (n := n) (by omega) (by have := h.start; omega) (by omega) b
  have z' := Posted.product h.seen (by omega)
    (Posted.up p (Nat.add_le_add_left (le_max_left F.steps 5) i))
    (Posted.up q (Nat.add_le_add_left (le_max_right F.steps 5) i))
  rw [show i+(subFee F n).steps = i+max F.steps 5+1 from (Nat.add_assoc _ _ _).symm]
  refine z'.rename (fun x => (x,x)) (fun _ _ e => ⟨e,e⟩) ?_ ?_
  · intro s x _
    change max (F.gain (z x)*L x) (armGain (z x)*L x)+8 ≤
      (max (F.gain (z x)) (arm_tame.upper (z x))+8)*L x
    rw [Nat.add_mul]
    exact Nat.add_le_add (max_le (Nat.mul_le_mul_right _ (le_max_left ..))
      (Nat.mul_le_mul_right _ ((arm_tame.dominated _).trans (le_max_right ..))))
      (Nat.le_mul_of_pos_right _ (b.pos x))
  intro s x y d e g
  rcases Nat.lt_or_ge (time x) (time y) with q|q
  · exact .inl (Pivot.restore (l _ _ (T.forget (b.place _ _ d)))
      (l _ _ (T.forget (b.place _ _ e))) (g.1.resolve_right (Nat.not_le_of_lt q))
      (g.2.resolve_right (Nat.not_le_of_lt q)))
  exact .inr q

end PaintCost
#print axioms PaintCost.SubPrice.outline
end
end SCG.Hardy
