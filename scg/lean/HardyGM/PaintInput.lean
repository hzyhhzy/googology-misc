import HardyGM.Patterns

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


structure Input (w : Lane) (c : ℕ) (H : I → ColouredPainting χ) (D : Family P I)
    (M : P.Pt → ℕ) (i : ℕ) (Y : Family P (Stamped α)) (value : Stamped α → ℕ)
    (m : ℕ) (time L z : I → ℕ) : Prop where
  paid : Posted w c Y (Stamped.rel χ.unionLE) M i value
  used : ∀ s x, D.on s x → ∀ e ∈ (H x).Γ.E,
    Y.on s (time x,(H x).φ e) ∧ value (time x,(H x).φ e) ≤ L x
  pos : ∀ x, 0 < L x
  size : ∀ s x, D.on s x → m ≤ z x ∧ (H x).Γ.V.ncard ≤ z x ∧ (H x).Γ.E.ncard ≤ z x
  clock : OrderedSize time z

def read (hd : χ.IsDisjoint) (x : Stamped (ColourScheme.Colour hd)) : Stamped α :=
  (x.1,x.2.val)

def colours (hd : χ.IsDisjoint) (Y : Family P (Stamped α)) : Family P (Stamped (ColourScheme.Colour hd)) :=
  ⟨fun s x => Y.on s (read hd x),fun e h => Y.grow e h⟩

def heartClass (hd : χ.IsDisjoint) (T : Roster P (Place χ)) (θ : ℕ) :
    Roster P (PartialPatchwork (ColourScheme.Colour hd) S (Set S)) where
  all := hearts hd T.all θ
  part t z L := hearts hd (T.part t z L) θ
  forget := by
    rintro t z L s x ⟨X,⟨v,e⟩,b,n⟩
    exact ⟨X,⟨T.forget v,e⟩,b,n⟩
  more := by
    rintro t z L z' L' h l s x ⟨X,⟨v,e⟩,b,n⟩
    exact ⟨X,⟨T.more h l v,e⟩,b,n⟩

def origin (M : P.Pt → ℕ) (credit : Credit) (Ω : Type) : Origin P Ω :=
  ⟨M,fun _ => 0,fun _ _ _ => True,credit⟩

variable {m : ℕ}

theorem Input.budget (b : Input w c H D M i Y value m time L z) (hd : χ.IsDisjoint) :
    Budgeted w c (fun x => (H x).toPatchwork hd) D M i (colours hd Y)
      (value ∘ read hd) m time L z := by
  refine ⟨b.paid.rename (read hd) (fun _ _ a => a) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => h),?_,b.pos,b.size⟩
  intro s x d e u
  change Y.on s (time x,((H x).colour hd e).val) ∧ value (time x,((H x).colour hd e).val) ≤ L x
  rw [(H x).colour_val hd u]
  exact b.used _ _ d _ u

theorem Input.carry (b : Input w c H D M i Y value m time L z) (hd : χ.IsDisjoint) :
    Carried (origin M (snapshot w c i) (ColourScheme.Colour hd)) (OrderIso.refl _).toOrderEmbedding
      (fun x => (H x).toPatchwork hd) D M time L z :=
  ⟨fun _ => le_rfl,b.clock,fun _ _ _ => Nat.zero_le _,fun _ _ _ _ _ _ _ => trivial⟩

end PaintCost
#print axioms PaintCost.Input.budget
#print axioms PaintCost.heartClass
end
end SCG.Hardy
