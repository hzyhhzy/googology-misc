import GM.PivotTangles
import GM.Selected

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
namespace Pivot
variable {rot : Pivot χ.Ω3}

structure Four (rot : Pivot χ.Ω3) (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ)
    (n B : ℕ) (ω : Set S → List α) : Prop where
  rep : Repair rot b0 hd F (B+1) (repFlaw (cap := cap) (B+1))
  dist : ∀ a, Repair rot b0 hd F (a+1+1) (distanceFlaw (cap := cap) a)
  free : ∀ a, Repair rot b0 hd F (a+1) (freedomFlaw (cap := cap) a)
  side : ∀ t ∈ χ.Φ.longSides, Repair rot b0 hd F (((ω t).length+1)*(n/2))
    (sideFlaw (cap := cap) t (n/2) (ω t))

-- Adapted from GraphMinor/GM19/Section15b.lean (not_orientedlyBad_of_disjoint).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Four.high {test : TangleDatum cap χ → Prop} (h : Four rot b0 cap hd F x n B ω)
    (hn : 8 ≤ n) (he : Even n) (hw : ∀ side ∈ χ.Φ.longSides, IsBorderLabels x side (ω side))
    (hb : B = 5 ^ (2 * x.Γ.E.ncard + 2) * n)
    (y : Paid b0 Y χ.unionLE) (u : ∀ s z, F.on s z → colours Y s z)
    (ins : Repair rot b0 hd F (4*n*5^(2*x.Γ.E.ncard)+3)
      (fun d => B < d.rep ∧ ((B+2 : ℕ) : ℕ∞) < 2 * Painting.dist d.rad ∧
        ¬ d.IsFlawedInDistance B ∧ test d))
    (fail : ∀ s (d : TangleDatum cap χ), F.on s d.P → missedWith cap test n ω d) :
    Paid b0 (F.subset (Wide cap B)) rot.loose := by
  obtain ⟨A,gA,jA⟩ := h.rep
  choose D gD jD using h.dist
  choose G gG jG using h.free
  choose U gU jU using fun t : χ.Φ.longSides => h.side t.1 t.2
  obtain ⟨H,gH,jH⟩ := ins
  have : Finite χ.Φ.longSides := χ.Φ.finite_longSides.to_subtype
  let D' := Paint.join (fun i : Fin (B+1) => D i.val)
  let G' := Paint.join (fun i : Fin (B+1) => G i.val)
  let M := plus (plus (plus (plus A D') G') (Paint.join U)) H
  have gM : Good rot b0 M := (((gA.plus (Good.join (fun i : Fin (B+1) => gD i))).plus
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

def Low (rot : Pivot χ.Ω3) (b0 : Charge) (cap : IsCappedSurface S Shat) (F : Family P (ColouredPainting χ)) :=
  ∀ m, Paid b0 (F.subset (fun y => ¬Wide cap m y)) rot.flex

theorem Low.sub {G : Family P (ColouredPainting χ)} (h : Low rot b0 cap F)
    (t : ∀ s x, G.on s x → F.on s x) : Low rot b0 cap G :=
  fun m => (h m).sub (fun s x e => ⟨t s x e.1,e.2⟩)

theorem Low.pull (h : Low rot b0 cap F) (f : Base P Q) : Low rot b0 cap (F.pull f) :=
  fun m => (h m).pull f

def Selected (rot : Pivot χ.Ω3) (b0 : Charge) (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint)
    (F : Family P (ColouredPainting χ)) (x : ColouredPainting χ) :=
  ∀ n, 8 ≤ n → Even n → ∀ ω, (∀ t ∈ χ.Φ.longSides, IsBorderLabels x t (ω t)) →
    Four rot b0 cap hd F x n (5 ^ (2*x.Γ.E.ncard+2)*n) ω ∧
    ∀ e ∈ trios x, Repair rot b0 hd F (4*n*5^(2*x.Γ.E.ncard)+3)
      (internalFlaw (cap := cap) x.Γ.E.ncard n 3 (x.φ e))

omit [T2Space S] in
theorem Selected.sub {G : Family P (ColouredPainting χ)}
    (h : Selected rot b0 cap hd F x) (e : ∀ s y, G.on s y → F.on s y) :
    Selected rot b0 cap hd G x := by
  intro n v u ω w
  obtain ⟨k,q⟩ := h n v u ω w
  exact ⟨⟨k.rep.restrict e (fun _ g => g),fun a => (k.dist a).restrict e (fun _ g => g),
    fun a => (k.free a).restrict e (fun _ g => g),
    fun t i => (k.side t i).restrict e (fun _ g => g)⟩,
    fun t i => (q t i).restrict e (fun _ g => g)⟩

theorem trio_residual (hd : χ.IsDisjoint) {A : Set (ColouredPainting χ)} (cl : IsPaintingClass χ A)
    (p : x ∈ A) (r : rot.Firm x) (z : Paid b0 Y χ.unionLE)
    (u : ∀ s t, F.on s t → colours Y s t)
    (e : ∀ s t, F.on s t → t ∈ A ∧ rot.Firm t ∧ ¬rot.flex x t)
    (l : Low rot b0 cap F) (a : Selected rot b0 cap hd F x)
    (xc : (trios x).Nonempty) (fw : ∀ s t, F.on s t → Companions t.Γ ∧ samePairs x t) :
    Paid b0 F rot.flex := by
  obtain ⟨n,hn,he,ω,hw,b⟩ := theorem_15_2_proof S Shat α cap χ x
  let B := 5 ^ (2 * x.Γ.E.ncard + 2) * (n+12)
  have g : Paid b0 (F.subset (Wide cap B)) rot.loose := by
    obtain ⟨out,ins⟩ := a (n+12) (by omega) (he.add (by decide)) ω hw
    choose H g j using fun e : trios x => ins e.1 e.2
    refine Four.high (test := lost cap x (n+12)) out (by omega) (he.add (by decide))
      hw rfl z u ⟨Paint.join H,Good.join g,?_⟩ ?_
    · rintro s D d ⟨a,b,c,e,t,o⟩
      obtain ⟨K,p,l⟩ := j ⟨e,t⟩ s D d ⟨a,b,c,o⟩
      exact ⟨K,p,⟨_,l⟩⟩
    intro s D d
    have v := e s D.P d
    refine trio_loss ?_ xc (fw _ _ d).1 (fw _ _ d).2
    refine b D ?_ (fun h => v.2.2 (r _ (rot.of_infl h)))
    rcases cl.similarly_oriented with h|⟨o,h⟩
    · exact Or.inl h
    refine Or.inr ⟨o,fun t m => h t ?_⟩
    rcases m with rfl|rfl
    · exact p
    exact v.1
  have k : Paid b0 (F.subset (Wide cap B)) rot.flex := g.rename (f := id) (fun _ _ d => d)
    (fun s t t' d _ h => (e s t d.1).2.1 t' h)
  exact Paid.split k (l B) (Wide cap B) (fun _ _ d i => ⟨d,i⟩) (fun _ _ d i => ⟨d,i⟩)

#print axioms trio_residual
end Pivot

end Paint

end
end SCG.GMT
