import HardyGM.BarePull
import HardyGM.ThinBounded
import HardyGM.FlexSurface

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
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Set TreesOf Costs PaintCost
namespace BareRate
variable {S I Ω : Type} [Preorder Ω] [TopologicalSpace S]
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {Γ Γ' : GM19.Painting S} {A : Motion Ω} {q₀ : Ω} {w : Lane} {m : ℕ}
  {Y U : Family P (Stamped Ω)} {value h₀ : Stamped Ω → ℕ}
  {D : Family P I} {time L z : I → ℕ} {F : Fare}

open Wallet
variable {G : ℕ → Fare} {fixed : Bool}
  {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

def thinFee (F : Fare) (m : ℕ) : Fare where
  margin := (readFee F).margin
  steps := (readFee F).steps+m
  initial := F.initial
  gain := ⟨⟨fun n => (readFee F).gain (4*n)+8*m,fun _ _ h =>
    Nat.add_le_add_right ((readFee F).gain.mono (Nat.mul_le_mul_left 4 h)) _,
    fun _ => Nat.add_pos_left ((readFee F).gain.pos _) _⟩,
    ((readFee F).gain.tame.comp ((Tame.const 4).mul Tame.var)).add (Tame.const _)⟩

theorem thin_uniform (h : Costs.Uniform G) {K : ℕ → ℕ} (k : Tame K) :
    Costs.Uniform (fun p => thinFee (G p) (K p)) := by
  have g := read_uniform h
  refine ⟨g.margin,g.steps.add k,g.initial,?_⟩
  obtain ⟨f,a,b⟩ := g.gain
  have l := (Tame.const 4).mul Tame.var
  refine ⟨_,(a.comp l).add ((Tame.const 8).mul k.upper.tame),?_⟩
  intro p t n i j
  exact Nat.add_le_add (b _ _ _ (i.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
    (Nat.mul_le_mul_left _ j))
    (Nat.mul_le_mul_left 8 ((k.dominated _).trans (k.upper.mono i)))

theorem spare (F : Fare) {v Z : ℕ} (x : v ≤ Z) (y : 0 < Z) (z : ℕ) :
    max v 4 + 8 ≤ (readFee F).gain z*Z := by
  have h : 14 ≤ (readFee F).gain z := Nat.le_add_left ..
  exact (show _ ≤ 14*Z by omega).trans (Nat.mul_le_mul_right Z h)

theorem sharp_at (page : FullPage false 2 G) (m : ℕ) :
    Flex.Sharp m (thinFee (G (6*m)) (6*m)) := by
  intro j P I S Ω _ _ _ hS hc a₀ b₀ c₀ n ga gb gc ng he w c i M a A q Y U value h D time L z
    Γ φ rd e paid meter small act clk l size fit shape
  obtain ⟨Φ,lim,e₀⟩ := ThinVolume.thin_bounded S hS hc
  choose f Γ' be thin cp bd using fun x => e₀ (Γ x) (shape x)
  obtain ⟨Shat,_,⟨cap⟩⟩ := exists_cappedSurface _ S hS hc rfl
  have g : difficulty Shat ≤ 6*m := by rw [cap_rank cap he.some];omega
  have v : Φ.V.ncard ≤ 6*m := by
    have y : numCuffs S = c₀ := GM17.ncard_cuffs_of_homeo he.some
    omega
  have r : Ready (readFee (G (6*m))) P M w c := ⟨rd.seen,rd.room,rd.start,rd.seed⟩
  have b : Funding Y U q value h M w c i a := by
    refine fund r e paid meter small ?_
    rintro s ⟨t,x⟩ u l
    have t' := act t (h (t,x))
    exact t'.rigid ((t'.compat _ _ l).1.mpr (t'.live s x ⟨u,le_rfl⟩))
  let o := (act 0 0).compat
  let X := fun x => thinPainting (thin x) hS hc (φ x) q
  let B := gathered hS hc Φ n q
  have p : Posted w c D (Records (fun x y =>
      Pivot.flex (χ := thinScheme hS hc Φ q) (axis o) (X x) (X y)) time)
      M (i+(readFee (G (6*m))).steps) (fun x => (readFee (G (6*m))).gain (4*z x)*L x) := by
    refine b.read (B₀ := B) (X := X) (z := fun x => 4*z x) page (n := n) (by omega)
      cap g v r (b.mobile o act) (by intro h;cases h) (fun _ y => y.1) (fun _ y => y.2)
      (clk.post (g := fun x => 4*x) (fun _ _ h => Nat.mul_le_mul_left _ h) (by intro;omega)) l ?_
    intro s x d
    obtain ⟨a₁,a₂,a₃⟩ := size _ _ d
    refine ⟨a₁.trans (by omega),⟨cp x,(fit _ _ d).few _⟩,(fit _ _ d).fits _,?_⟩
    change (Γ' x).V.ncard ≤ 4*z x ∧ (Γ' x).E.ncard ≤ 4*z x
    rw [(thin x).V_eq]
    exact ⟨(ncard_image_le (Γ x).finite_V).trans (a₂.trans (by omega)),
      (bd x).trans (Nat.mul_le_mul_left 4 a₃)⟩
  have k : i+2 ≤ i+(readFee (G (6*m))).steps := by
    change i+2 ≤ i+(4+(G (6*m)).steps+2)
    omega
  have u := pull o hS hc b.seen b.room ((by decide : 2 ≤ 6).trans b.money)
    paid Γ Γ' φ (fun s x d K u =>
      ⟨((fit s x d).all _ u).1,spare _ ((fit s x d).all _ u).2 (l x) _⟩)
    f be q thin p k v
  exact Posted.grow u (Nat.add_assoc ..).le (fun x =>
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right (8*(6*m)) (l x)) _).trans (Nat.add_mul ..).ge)

theorem sharp : ∃ F, Costs.Uniform F ∧ ∀ m, Flex.Sharp m (F m) := by
  obtain ⟨G,u,g⟩ := dynamic_bound 2
  have t := (Tame.const 6).mul Tame.var
  exact ⟨_,thin_uniform (u.compose t) t,sharp_at g⟩

end BareRate
#print axioms BareRate.sharp

end
end SCG.Hardy
