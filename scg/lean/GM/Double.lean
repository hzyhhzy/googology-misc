import GM.Interior
import GraphMinor.GM19.Section4b

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}

namespace Turn

def untag : ((α × Bool) ⊕ (α × Bool)) → (α ⊕ α) := Sum.map Prod.fst Prod.fst

def mark : ((α × Bool) ⊕ (α × Bool)) → ((α ⊕ α) ⊕ (α ⊕ α))
  | .inl (a,true) => .inl (.inl a)
  | .inl (a,false) => .inr (.inl a)
  | .inr (a,true) => .inl (.inr a)
  | .inr (a,false) => .inr (.inr a)

def adjust (T : Palette P χ) : Palette P χ.orient where
  main := ⟨fun s q => T.main.on s (untag q), fun h w => T.main.grow h w⟩
  rim t := ⟨fun s q => (T.rim t).on s q.1 ∧ q.2 = true,
    fun h w => ⟨(T.rim t).grow h w.1,w.2⟩⟩

theorem fitsMark {q : (α × Bool) ⊕ (α × Bool)} (e : (adjust T).main.on s q) :
    (T.main.sum T.main).on s (mark q) := by
  rcases q with ⟨_,_|_⟩|⟨_,_|_⟩ <;> exact e

theorem mark_comp {q r : (α × Bool) ⊕ (α × Bool)}
    (h : either (insideRel χ) (insideRel χ) (mark q) (mark r)) :
    insideRel χ.orient q r := by
  rcases q with ⟨_,_|_⟩|⟨_,_|_⟩ <;> rcases r with ⟨_,_|_⟩|⟨_,_|_⟩ <;>
    simp only [mark] at h <;> cases h <;> rename_i k <;> cases k <;> constructor <;> exact ⟨by assumption,rfl⟩

def account (m : Account T d) : Account (adjust T) (Hessenberg.plus d d) where
  main := (m.main.sum m.main).map mark (fun _ _ e => fitsMark e)
    (fun _ _ _ _ _ h => mark_comp h)
  slots := m.slots
  rim t := (m.rim t).map Prod.fst (fun _ _ h => h.1)
    (fun _ _ _ a b h => ⟨h,a.2.trans b.2.symm⟩)

theorem allowed {B : Set S → Prop} (p : ∀ e, B e → (tilde e).ncard = 3)
    (h : T.Allows s x) : (adjust T).Allows s (x.orient B p) := by
  refine ⟨h.two,h.three,?_⟩
  intro e v t k
  exact ⟨h.long e v t k,((x.orient B p).border_mem e v _ t.2.1 k).2⟩

#print axioms account
#print axioms allowed

end Turn

end Paint

end
end SCG.GMT
