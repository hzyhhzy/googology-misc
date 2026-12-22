import HardyGM.PaintRates
import HardyGM.Multichoice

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


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

def joined (U : J → Roster P (Place χ)) : Roster P (Place χ) where
  all := Paint.join (fun x => (U x).all)
  part t z L := Paint.join (fun x => (U x).part t z L)
  forget := by
    rintro _ _ _ _ _ ⟨i,p⟩
    exact ⟨i,(U i).forget p⟩
  more := by
    rintro _ _ _ _ _ l r _ _ ⟨i,p⟩
    exact ⟨i,(U i).more l r p⟩

def joinFee (F : Fare) (n : ℕ) : Fare where
  margin := F.margin
  steps := F.steps+1
  initial := ⟨⟨fun t => F.initial t + n,fun _ _ h => Nat.add_le_add_right (F.initial.mono h) _,
    fun _ => Nat.add_pos_left (F.initial.pos _) _⟩,F.initial.tame.add (Tame.const _)⟩
  gain := addFive F.gain

def split (D : Family P I) (X : I → Labelled χ β) (T : Roster P (Place χ))
    (time z L : I → ℕ) : Family P I where
  on s x := D.on s x ∧ (T.part (time x) (z x) (L x)).on s (X x).place
  grow e h := ⟨D.grow e h.1,(T.part _ _ _).grow e h.2⟩

theorem LabelBudget.split {a b : ℕ} (h : LabelBudget w c X D M i T π Y' rate a time L z)
    (T' : Roster P (Place χ)) (l : b ≤ a) :
    LabelBudget w c X (PaintCost.split D X T' time z L) M i T' π Y' rate b time L z :=
  ⟨h.paid,h.valid,fun _ _ d => d.2,fun _ _ d => h.used _ _ d.1,h.pos,
    fun _ _ d => l.trans (h.size _ _ d.1),fun _ _ d => h.arms _ _ d.1,h.clock⟩

theorem Places.join [Finite J] (r : Nat.card J ≤ n) (a : ∀ x, Places rot (U x) M u₀ F) :
    Places rot (joined U) M u₀ (joinFee F n) := by
  intro k Q f β π h I X D N w c i Y rate time L z v act m b
  have t : F.initial w.top+n ≤ c := v.seed
  have u : Ready F Q N w c := ⟨v.seen,v.room,v.start,by omega⟩
  let B (x : J) := split D X ((U x).pull f) time z L
  have p : ∀ x, Posted w c (B x) (Records (compare rot π X) time)
      N (i+F.steps) (fun x => F.gain (z x)*L x) :=
    fun x => a x f π h _ _ u act m (b.split _ (Nat.le_add_right _ n))
  have r' := Posted.cover (D := D) v.seen ((Nat.le_add_right ..).trans v.room)
    (show Nat.card J ≤ c by omega) p (by
      intro s x d
      obtain ⟨l,v⟩ := b.place s x d
      exact ⟨l,d,v⟩)
  rw [show i+(joinFee F n).steps = i+F.steps+1 from (Nat.add_assoc _ _ _).symm]
  refine Posted.grow r' le_rfl ?_
  intro x
  change F.gain (z x)*L x+5 ≤ (F.gain (z x)+5)*L x
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (b.pos x)) _

structure ReadyPlaces (rot : Pivot χ.Ω3) (T : Roster P (Place χ)) (M : P.Pt → ℕ)
    (u₀ : Credit) (F : Fare) : Prop where
  wb : IsWellBehavedPlaces (support T.all)
  paid : Places rot T M u₀ F

theorem ReadyPlaces.join [Finite J] [T2Space S] (r : Nat.card J ≤ n)
    (a : ∀ x, ReadyPlaces rot (U x) M u₀ F) :
    ReadyPlaces rot (joined U) M u₀ (joinFee F n) := by
  refine ⟨?_,Places.join r (fun x => (a x).paid)⟩
  apply IsWellBehavedPlaces.mono (IsWellBehavedPlaces.iUnion
    (C := fun x => support (U x).all) (fun x => (a x).wb))
  rintro x ⟨s,i,h⟩
  exact Set.mem_iUnion.mpr ⟨i,s,h⟩

theorem join_uniform {G : ℕ → Fare} {N : ℕ → ℕ} (h : Costs.Uniform G) (u : Tame N) :
    Costs.Uniform (fun p => joinFee (G p) (N p)) := by
  refine ⟨h.margin,h.steps.add (Tame.const 1),?_,h.gain.plusFive⟩
  obtain ⟨f,b,m⟩ := h.initial
  exact ⟨_,b.add u.upper.tame,fun p t s i j =>
    Nat.add_le_add (m _ _ _ i j) ((u.dominated p).trans (u.upper.mono i))⟩

end PaintCost
#print axioms PaintCost.ReadyPlaces.join
end
end SCG.Hardy
