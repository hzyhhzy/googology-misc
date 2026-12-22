import GM.Motion
import GM.PaintResidual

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



structure Pivot (Ω : QuasiOrder α) extends Motion α where
  compat : toMotion.Compatible Ω.le
  valid : ∀ p x, x ∈ Ω.E → act p x ∈ Ω.E

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

def step (t : Set S → Spin) (e : Set S) : Spin := if (tilde e).ncard = 3 then t e else 1

theorem skip (t : Set S → Spin) (h : (tilde e).ncard = 2) : step t e = 1 := by simp [step,h]
theorem use (t : Set S → Spin) (h : (tilde e).ncard = 3) : step t e = t e := by simp [step,h]

def reshape (M : Pivot χ.Ω3) (t : Set S → Spin) (x : ColouredPainting χ) : GM19.Painting S :=
  { x.Γ with
    γ := fun e => M.word (step t e) (x.φ e) (x.Γ.γ e)
    γ_nodup := fun e h => M.nodup _ _ (x.Γ.γ_nodup e h)
    γ_set := fun e h => by simp only [Motion.mem]; exact x.Γ.γ_set e h }

def rep (M : Pivot χ.Ω3) (t : Set S → Spin) (x : ColouredPainting χ) : ColouredPainting χ where
  Γ := M.reshape t x
  φ e := M.act (step t e) (x.φ e)
  fits := by
    refine ⟨x.fits.V_subset,x.fits.short_sides,?_,x.fits.internally_three_connected,
      x.fits.size_three_region⟩
    intro e h a r b z
    change DirAgrees _ _ _ (M.word (step t e) (x.φ e) (x.Γ.γ e))
    rw [skip _ (x.Γ.border_edge _ h a).1,Motion.word_one]
    exact x.fits.border_dir e h a r b z
  internal_2_mem := by
    intro e h a b
    rw [skip _ b,M.one]
    exact x.internal_2_mem e h a b
  internal_3_mem e h a b := M.valid _ _ (x.internal_3_mem e h a b)
  border_mem := by
    intro e h r b a
    rw [skip _ (x.Γ.border_edge _ h a.1).1,M.one]
    exact x.border_mem e h r b a

theorem γ (M : Pivot χ.Ω3) (t : Set S → Spin) (x : ColouredPainting χ) (e : Set S) :
    (M.rep t x).Γ.γ e = M.word (step t e) (x.φ e) (x.Γ.γ e) := rfl

theorem φ (M : Pivot χ.Ω3) (t : Set S → Spin) (x : ColouredPainting χ) (e : Set S) :
    (M.rep t x).φ e = M.act (step t e) (x.φ e) := rfl

@[simp] theorem rep_one (M : Pivot χ.Ω3) (x : ColouredPainting χ) :
    M.rep (fun _ => 1) x = x := by
  simp [rep,reshape,step,M.one]

def flex (M : Pivot χ.Ω3) (x y : ColouredPainting χ) := ∃ t, linear (M.rep t x) y

def loose (M : Pivot χ.Ω3) (x y : ColouredPainting χ) := ∃ t, infl (M.rep t x) y

theorem of_linear (M : Pivot χ.Ω3) (h : linear x y) : M.flex x y :=
  ⟨fun _ => 1,by rwa [rep_one]⟩

theorem of_infl (M : Pivot χ.Ω3) (h : infl x y) : M.loose x y :=
  ⟨fun _ => 1,by rwa [rep_one]⟩

variable [T2Space S] [T2Space Shat]

omit [T2Space S] in
theorem wide (M : Pivot χ.Ω3) (t : Set S → Spin) (h : Wide cap n x) :
    Wide cap n (M.rep t x) := by
  obtain ⟨r,u,v⟩ := h
  exact ⟨⟨r.G,r.isPreRadial,r.maximal⟩,u,v⟩

def Firm (M : Pivot χ.Ω3) (x : ColouredPainting χ) := ∀ y, M.loose x y → M.flex x y

theorem radius (M : Pivot χ.Ω3) (cap : IsCappedSurface S Shat) :
    ∃ m, ∀ x : ColouredPainting χ, Wide cap m x → M.Firm x := by
  obtain ⟨m,a⟩ := rigid_radius cap χ
  exact ⟨m,fun _ w y ⟨t,e⟩ => ⟨t,a _ (M.wide t w) y e⟩⟩

#print axioms radius
end Pivot

end Paint

end
end SCG.GMT
