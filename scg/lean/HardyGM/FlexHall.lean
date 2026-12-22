import HardyGM.FlexPigment

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

variable {X₀ : GradedSurface} {S : Type} [TopologicalSpace S]
  {C : CuffParam X₀.S} {R : Patchwork Ω α β} {B : Side X₀ C R}
  {Γ : I → GM20.Painting S} {φ : I → Set S → Ω}
  {g : ℕ → ℕ} {N : ℕ}

def chamber (C : CuffParam X₀.S) (H : I → Patchwork Ω α β)
    (J : I → Set β) (D : Family P I) (T : Stock P A) (n : ℕ) (time L : I → ℕ) :
    Family P (I × (Σ R : Patchwork (Pair Ω (WithBot Ω)) α β, Side X₀ C R)) where
  on s x := D.on s x.1 ∧ (∃ t, x.2.1 = (colour A).roll t (mark (J x.1) (H x.1))) ∧
    Siding.Scheme (paints (T.full (time x.1) (L x.1)) (T.live (time x.1) (L x.1)))
      (Marked.line (T.live (time x.1) (L x.1)) (WithBot Ω)) s n (pin Ω) x.2.2
  grow := by
    intro s s' x e h
    exact ⟨D.grow e h.1,h.2.1,(rooms X₀ C (paints (T.full (time x.1) (L x.1))
      (T.live (time x.1) (L x.1))) (Marked.line (T.live (time x.1) (L x.1)) (WithBot Ω))
      (pin Ω) n).grow (x := x.2) e h.2.2⟩

def hallFee (k : ℕ) (F : Fare) := bump k (sideFee k F)

theorem Sharp.hall [WellQuasiOrderedLE Ω] (a : Sharp m F)
    (model : Rates.SurfaceBudget m X₀) (nm : N+n+1 ≤ m) (code : cellCount (2*m+2) ≤ k)
    (C : CuffParam X₀.S)
    (p : k ≤ c) (v : Ready (hallFee k F) P M w c) (u : Funds T w c M i)
    (d : Clocked k (hallFee k F) w D time L z) (eq : T.price = T.toll)
    (sz : ∀ s x, D.on s x →
      (H x).G.vertexSet.ncard ≤ z x ∧ (H x).G.edgeSet.ncard ≤ z x)
    (good : ∀ s x, D.on s x → T.good s (time x) (L x) (H x) (J₀ x))
    (shape : ∀ s x, D.on s x → Marked.Fits (SurfaceSet X₀ N) n (H x) (J₀ x)) :
    Posted w c D (Records (matching A H J₀) time) M (i+(hallFee k F).steps)
      (fun x => (hallFee k F).gain (z x)*L x) := by
  have : WellQuasiOrderedLE (Pair Ω (WithBot Ω)) :=
    wqo_disjointUnion (inferInstance : WellQuasiOrderedLE Ω) bottom_wqo
  let E := chamber (X₀ := X₀) C H J₀ D T (N+n+1) time L
  have b : Clocked k (sideFee k F) w E (time ∘ Prod.fst)
      (fun x => weight (z x.1)*L x.1) (z ∘ Prod.fst) :=
    ⟨d.size.pre _,fun x => d.thicken.pos x.1,fun _ _ h => d.start _ _ h.1,
      fun _ _ h => d.large _ _ h.1⟩
  have t := u.paint v.seen ((Nat.le_add_right ..).trans v.room) eq
    (by have := v.start; omega)
  have g := a.side (Ω := Pair Ω (WithBot Ω)) (A := colour A)
    (H := fun x => x.2.fst) (q := pin Ω) (D := E) (C := C)
    model nm code (fun x => x.2.snd) p (earlier v) t b (fun h => h)
    (by
      rintro s x ⟨h,⟨j,r⟩,_⟩
      rw [r]
      exact sz _ _ h)
    (fun s x m => painted (d.pos _) (z x.1) eq m.2.2)
  have j' : i+3+(sideFee k F).steps ≤ i+(hallFee k F).steps := by
    simp only [hallFee,bump]
    omega
  refine (Posted.up g j').represent
    (fun x y => y.1 = x ∧ ∃ t, y.2.fst = (colour A).roll t (mark (J₀ x) (H x))) ?_ ?_
  · intro s x h
    obtain ⟨B,b⟩ := (shape _ _ h).choose_side C
    obtain ⟨t,C,q⟩ := Marked.pick B b (good _ _ h)
    exact ⟨⟨x,_,C⟩,⟨h,⟨t,rfl⟩,q⟩,⟨rfl,t,rfl⟩,(Nat.mul_assoc ..).ge⟩
  rintro _ _ x y ⟨rfl,t₀,c⟩ ⟨rfl,v,d⟩ (⟨p,g⟩|b)
  · left
    change Simulated ((colour A).roll p x.2.fst) y.2.fst at g
    rw [c,d,Motion.roll_roll] at g
    exact unmark (Motion.both t.compat g)
  exact Or.inr b

#print axioms Sharp.hall

end Flex
end
end SCG.Hardy
