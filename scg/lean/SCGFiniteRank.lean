import SCGProduct
import SCGAtZero

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {I : Type}

def discrete (D : Family P A) (R : A → A → Prop) (h : ∀ x, R x x) : Cover D R (budget 0) where
  Item := ULift A
  valid _ _ := True
  accepts i x := x = i.down
  key _ := 0
  bound _ := Ω_pos _
  ctrl _ := Hull.zero
  grow _ _ := trivial
  split := by
    rintro _ i _ _ _ rfl
    refine ⟨[],by simp,?_⟩
    rintro _ _ _ _ rfl k
    exact (k (h _)).elim

theorem Fixed.finite [Finite A] (D : Family P A) (R : A → A → Prop) (h : ∀ x, R x x) :
    Fixed D R := by
  classical
  letI := Fintype.ofFinite A
  apply (discrete D R h).fixed
  intro s
  refine ⟨(Finset.univ : Finset (ULift.{1} A)).toList,fun _ _ => trivial,?_⟩
  intro _ _ x _
  exact ⟨ULift.up x,Finset.mem_toList.mpr (Finset.mem_univ (ULift.up x)),rfl⟩

variable {C : I → Type} {U : ∀ i, Family P (C i)} {T : ∀ i, C i → C i → Prop}

def union (U : ∀ i, Family P (C i)) : Family P (Σ i, C i) :=
  ⟨fun s x => (U x.1).on s x.2,fun {_ _ x} e => (U x.1).grow e⟩

inductive samePart (T : ∀ i, C i → C i → Prop) : (Σ i, C i) → (Σ i, C i) → Prop
  | comp {i : I} {x y : C i} : T i x y → samePart T ⟨i,x⟩ ⟨i,y⟩

def blocks (f : ∀ i, Gauge (U i) (T i) γ) : Cover (union U) (samePart T) γ where
  Item := Σ i, Stage (C i)
  valid s p := (f p.1).Allows s p.2
  accepts p y := ∃ x, y = ⟨p.1,x⟩ ∧ Fresh (T p.1) p.2.prev x
  key p := p.2.cap
  bound h := h.lt.trans (level_lt (Nat.lt_succ_self _))
  ctrl h := h.name
  grow e h := h.grow e
  split := by
    rintro s ⟨i,p⟩ _ h d ⟨x,rfl,e⟩
    obtain ⟨q,u,t,r⟩ := h.step (x := x) d e
    refine ⟨[⟨i,q⟩],?_,?_⟩
    · intro y m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨u,t⟩
    rintro s' a _ _ ⟨y,rfl,g⟩ z
    refine ⟨⟨i,q⟩,by simp,y,rfl,?_⟩
    change Fresh (T i) q.prev y
    rw [r]
    exact g.cons fun l => z (.comp l)

theorem Fixed.sigma [Finite I] (a : ∀ i, Fixed (U i) (T i)) :
    Fixed (union U) (samePart T) := by
  letI := Fintype.ofFinite I
  choose n h using a
  let m := Finset.univ.sup n
  let g := fun i => Classical.choice (Ranked.mono (h i)
    (budget_mono (show n i ≤ m from Finset.le_sup (f := n) (Finset.mem_univ i))))
  apply (blocks g).fixed
  intro s
  let r := fun i => (⟨i,(g i).stage s []⟩ : Σ i, Stage (C i))
  refine ⟨Finset.univ.toList.map r,?_,?_⟩
  · intro p k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact (g i).allows (Live.nil _)
  rintro _ _ ⟨i,x⟩ _
  exact ⟨r i,List.mem_map.mpr ⟨i,by simp,rfl⟩,x,rfl,by change Fresh (T i) [] x; simp [Fresh]⟩

#print axioms Fixed.sigma

end
end SCG.Upper
