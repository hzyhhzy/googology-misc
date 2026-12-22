import HardyGM.Delayed
import HardyGM.Listed
import HardyGM.Prior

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

open Rates.Features Topology GM11 Slice Set
variable {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

structure DueEarlier (cap : IsCappedSurface S Shat) (a γ : O) (w : Lane) (i : ℕ) : Prop where
  gap : (firstPart cap a false).start + Λ ≤ γ
  rank : (firstPart cap a false).start ≤ w.step i

theorem DueEarlier.next (h : DueEarlier cap a γ w i) (r : i ≤ n) :
    DueEarlier cap a γ w n :=
  ⟨h.gap,h.rank.trans (w.monotone r)⟩

theorem DueEarlier.priced [Nonempty α]
    (r : DueEarlier cap a γ w i) (v : Prior j τ γ)
    (s : Scene cap χ W j 2 false) (h : Balances D₀ M 2 a L₀)
    (t : Together A₀) (l : j+4 ≤ w.top) :
    Invoice (D₀.rosterFor A₀ W) (upright χ.Ω3).flex M (w.step (i+1))
      (W.opening τ) (W.factor τ) := by
  have b := ticket_gap r.gap j (level cap χ L₀ + 1)
  have q := v (rot := upright _) b s h
    ⟨Or.inl ⟨rfl,by simp⟩,by simp,by simp⟩ (Or.inl t)
  exact q.enlarge (w.ticket_le r.rank l _) le_rfl

theorem pay_visit {d f t n z p : ℕ} (h : d+f ≤ z) (k : n ≤ t) (r : t ≤ z) :
    d+f*(n+p+1) ≤ z*(z+p+1) := by
  exact (Nat.add_le_add (Nat.le_mul_of_pos_right d (Nat.succ_pos (n+p)))
    le_rfl).trans (by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul h (Nat.succ_le_succ (Nat.add_le_add_right (k.trans r) _)))

theorem Listed.lower [Nonempty α] (m : Listed D₀ M w c i a) (r : DueEarlier cap a γ w i)
    (g : ∀ k, Prior k τ γ) (u' : StepLaw u τ)
    (l : j+5 ≤ w.top) (v : Shown P M w.start c) (t : Together A₀)
    (s : Scene cap χ W' (j+1) 2 false) (b : Delay W W' τ ℓ (w.setup c (i+2)))
    (e : ∀ s x, D.on s x →
      w.setup c (i+2) ≤ time x ∧ ℓ < time x ∧ u (W.space τ ℓ (time x)) ≤ z x ∧
      H x ∈ A₀ ∧ (D₀.labels (time x) (L x)).Allows s (H x) ∧
      sizeAt (τ (W.size (time x))) (H x)) :
    Posted w c D (Records (fun x y => linear (H x) (H y)) time) M
      (i+3) (fun x => z x*(z x+L x+1)+7+7) := by
  refine Posted.unload v (by omega) ?_
  intro Q f N p level' cargo
  have c' : Cargo f M N (w.step (i+1)) :=
    fun h => Cargo.use f cargo h (w.monotone (Nat.le_succ _))
  obtain ⟨L',d⟩ := m.balances p c'
  have a' := r.priced (g _) s d t (by omega)
  refine Posted.borrow (v.pull f p) (by omega) a' le_rfl
    (fun x y => H x = y.val ∧ time x = y.time) ?_ ?_
  · intro s' x h
    obtain ⟨y,k,b',q,i',j'⟩ := e _ _ h
    have ny : w.setup c i ≤ time x :=
      (Nat.pow_le_pow_left (Nat.add_le_add_left (show i ≤ i+2 by omega) _) _).trans y
    have pos := b.positive.trans k
    let r := w.setup c i + L x + 1
    refine ⟨⟨H x,time x,r,pos,Nat.succ_pos _⟩,?_,⟨rfl,rfl⟩,?_⟩
    · obtain ⟨z',size⟩ := b.target k y
      refine ⟨_,q,Wallet.raise (Nat.le_succ _) (Wallet.debit_allows i' _),z',?_,j'⟩
      rw [size]
      exact j'
    exact pay_visit ((b.fees u' k y).trans b') ny
      ((W.input _).trans ((W.space_size τ ℓ _).le.trans ((u'.id_le _).trans b')))
  rintro x y s t ⟨m,n⟩ ⟨k,l⟩ (q|q)
  · exact Or.inl (by change linear (H x) (H y);rw [m,k];exact upright_linear q)
  exact Or.inr (by rw [n,l];exact q)

end PaintCost
#print axioms PaintCost.Listed.lower

end
end SCG.Hardy
