import GM.LastDefect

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

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

variable [T2Space S] [T2Space Shat]


structure Four (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ)
    (n B : ℕ) (ω : Set S → List α) : Prop where
  rep : Repair b0 hd F (B+1) (repFlaw (cap := cap) (B+1))
  dist : ∀ a, Repair b0 hd F (a+1+1) (distanceFlaw (cap := cap) a)
  free : ∀ a, Repair b0 hd F (a+1) (freedomFlaw (cap := cap) a)
  side : ∀ t ∈ χ.Φ.longSides, Repair b0 hd F (((ω t).length+1)*(n/2))
    (sideFlaw (cap := cap) t (n/2) (ω t))

def missedWith (cap : IsCappedSurface S Shat) (test : TangleDatum cap χ → Prop)
    (n : ℕ) (ω : Set S → List α) (D : TangleDatum cap χ) :=
  3 * n < 2 * D.rep →
    (∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ n) ∨
    (∃ G : GM19.Drawing Shat, G.IsCircuitOf D.rad.G ∧ G.E.ncard ≤ 2 * n ∧
      ((∃ t ∈ χ.Φ.longSides, cap.emb '' t ⊆ D.ins G) ∨
        G.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins G).ncard)) ∨
    (∃ t ∈ χ.Φ.longSides, D.NoSideMatch t (n/2) (ω t)) ∨
    test D

-- Adapted from GraphMinor/GM19/Section15b.lean (not_orientedlyBad_of_disjoint).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Four.high {test : TangleDatum cap χ → Prop} (h : Four b0 cap hd F x n B ω)
    (hn : 8 ≤ n) (he : Even n) (hw : ∀ side ∈ χ.Φ.longSides, IsBorderLabels x side (ω side))
    (hb : B = 5 ^ (2 * x.Γ.E.ncard + 2) * n)
    (y : Paid b0 Y χ.unionLE) (u : ∀ s z, F.on s z → colours Y s z)
    (ins : Repair b0 hd F (4*n*5^(2*x.Γ.E.ncard)+3)
      (fun d => B < d.rep ∧ ((B+2 : ℕ) : ℕ∞) < 2 * Painting.dist d.rad ∧
        ¬ d.IsFlawedInDistance B ∧ test d))
    (fail : ∀ s (d : TangleDatum cap χ), F.on s d.P → missedWith cap test n ω d) :
    Paid b0 (F.subset (Wide cap B)) infl := by
  obtain ⟨A,gA,jA⟩ := h.rep
  choose D gD jD using h.dist
  choose G gG jG using h.free
  choose U gU jU using fun t : χ.Φ.longSides => h.side t.1 t.2
  obtain ⟨H,gH,jH⟩ := ins
  have : Finite χ.Φ.longSides := χ.Φ.finite_longSides.to_subtype
  let D' := Paint.join (fun i : Fin (B+1) => D i.val)
  let G' := Paint.join (fun i : Fin (B+1) => G i.val)
  let M := plus (plus (plus (plus A D') G') (Paint.join U)) H
  have gM : Good b0 M := (((gA.plus (Good.join (fun i : Fin (B+1) => gD i))).plus
    (Good.join (fun i : Fin (B+1) => gG i))).plus (Good.join gU)).plus gH
  apply settled_bound (F := F.subset (Wide cap B)) (cap := cap) (L := M) hd (show 1 ≤ B+1 by omega) y gM.static gM.cost
    (fun s z a => u s z a.1)
  rintro s z ⟨p,r,q,c⟩
  let t := (nonempty_tieBreaker r).some
  refine ⟨r,t,?_⟩
  intro o 𝒯 a b
  let d : TangleDatum cap χ := ⟨z,r,t,o,𝒯,a⟩
  suffices v : ∃ K : RootedLocation d.P.Γ, K.Isolates d.tb (B+1) d.ord d.𝒯 ∧
      M.on s ⟨hd,d.P,K⟩ by
    obtain ⟨K,i,v⟩ := v
    exact ⟨K,v,i⟩
  refine isolate_with test hd hn he hw hb
    (𝒮 := {z | F.on s z}) (𝒞₁ := {u | A.on s u})
    (𝒞₂ := fun i => {u | (D i).on s u}) (𝒞₃ := fun i => {u | (G i).on s u})
    (𝒞₄ := {u | (Paint.join U).on s u}) (𝒞₅ := {u | H.on s u})
    (𝒞 := {u | M.on s u})
    (fun v l m k i f => jA s v l ⟨m,k,i,f⟩)
    (fun i => jD i s) (fun i => jG i s) ?_ ?_
    (fun _ v => Or.inl (Or.inl (Or.inl (Or.inl v))))
    (fun i l _ v => Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨i,Nat.lt_succ_of_le l⟩,v⟩))))
    (fun i l _ v => Or.inl (Or.inl (Or.inr ⟨⟨i,Nat.lt_succ_of_le l⟩,v⟩)))
    (fun _ v => Or.inl (Or.inr v)) (fun _ v => Or.inr v) d p q c b (fail s d p)
  · intro side m v l k
    obtain ⟨K,i,j⟩ := jU ⟨side,m⟩ s v l k
    exact ⟨K,i,⟨_,j⟩⟩
  exact fun d a b c e t => jH s d a ⟨b,c,e,t⟩

#print axioms Four.high

end Paint

end
end SCG.GMT
