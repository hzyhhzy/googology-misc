import HardyFew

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

open Graph Upper.CutNode
variable {p i : ℕ} {b : Allowance} {L : Envelope} {C : Profile}
  {W Y : Family P (CutNode p)}

variable {F : Amplifier}

/-- Only cores with at least five cells need a separate bound.
Each incoming label has the exact rooted bound of a relative minimal step. -/
def CorePrice (p n c : ℕ) (F : Amplifier) : Prop :=
  ∀ {j : ℕ}, j ≤ 3 → ∀ {P : Frame j} (Y : Family P (CutNode p)) (M : P.Pt → ℕ)
    (L : Envelope), Rooted Y CutNode.rel M (chargeAt CutNode.size L) →
    Tiered (LargeCore.active Y) LargeCore.relates M n c
      (fun x => F (p+x.parent.size)*L x.parent.size)

theorem CorePrice.small (h : p ≤ 4) : CorePrice p n c F := by
  intro _ _ _ _ _ _ _
  exact Tiered.empty (fun _ x => (x.empty h).elim)

def coreBill (p : ℕ) (F : Amplifier) (L : Envelope) (x : CutNode p) :=
  10010 * (F (p+x.size)*L x.size)

theorem coreBill_room (x : CutNode p) :
    10000 * L x.size + 5 ≤ coreBill p F L x := by
  have d := F.large L p x.size
  have q := L.pos x.size
  change L x.size ≤ F (p+x.size)*L x.size at d
  unfold coreBill
  omega

theorem coreBill_large (x : CutNode p) :
    F (p+x.size)*L x.size ≤ coreBill p F L x :=
  Nat.le_mul_of_pos_left _ (by decide)

theorem CorePrice.nonleaf (h : CorePrice p (b.layer 0) (b.setup 0) F)
    (dim : j ≤ 3) (lv : 3 ≤ b.limit) (tags : reserveTags ≤ b.tags)
    (a : A → CutNode p) (d : ∀ x, Plan (a x))
    (w : AtStage W CutNode.rel M b i (chargeAt CutNode.size L))
    (y : Rooted Y CutNode.rel M (chargeAt CutNode.size L))
    (z : ∀ s x, D.on s x → (a x).width = r)
    (u : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → W.on s y)
    (v : ∀ s x, D.on s x → ∀ y, (layers p).edge (a x) y → y.width = r → Y.on s y) :
    AtStage D (compareUsing a) M b (i+8) (fun x => coreBill p F L (a x)+5) := by
  let Q := fun x => 4 < (d x).n
  apply AtStage.casesOf (i := i+7) (f := fun x => coreBill p F L (a x)) (dim.trans lv) Q
  · let f := fun x : Subtype Q => (⟨a x.val,d x.val,x.property⟩ : LargeCore p)
    have a := AtStage.later (b := b) (i := 0) (h dim Y M L y) (Nat.zero_le (i+7))
    refine a.rename f ?_ (fun _ x _ => coreBill_large (f x).parent)
      (fun _ _ _ _ _ g => LargeCore.restore g)
    intro s x d l e t
    exact v s x.val d l e (t.trans ((f x).level.symm.trans (z _ _ d)))
  have u := few_cells (D := D.cut (fun x => ¬Q x)) (dim.trans lv) tags (fun x => a x.val)
    (fun x => d x.val) (fun x => Nat.le_of_not_gt x.property) w
    (fun s x => z s x.val) (fun s x => u s x.val)
  exact Tiered.mono u le_rfl le_rfl (fun x => coreBill_room (a x.val))

def cutProfile (F : Amplifier) : Profile := ⟨9,(Amplifier.const 10020).mul F⟩

theorem coreBill_finish (x : CutNode p) :
    coreBill p F L x + 5 + 5 ≤ payAt CutNode.size ((cutProfile F).gain.scale L p) x := by
  change _ ≤ (10020*F (p+x.size))*L x.size
  rw [Nat.mul_assoc]
  have u := Nat.mul_pos (F.pos (p+x.size)) (L.pos x.size)
  unfold coreBill
  omega

theorem CorePrice.rule (h : CorePrice p (b.layer 0) (b.setup 0) F)
    (lv : 3 ≤ b.limit) (tags : reserveTags ≤ b.tags) :
    RuleAt (layers p) (allOf single (CutNode p)) CutNode.rel (fun _ => 0)
      3 p b (cutProfile F) := by
  intro r _ u j v P a D W Y M L i _ w y z k h' v'
  let leaf := fun x : CutNode p => x.side.Subsingleton
  have dim : j ≤ 3 := by omega
  have non : AtStage (D.cut (fun x => ¬leaf x)) (onCut CutNode.rel (fun x => ¬leaf x)) M
      b (i+8) (fun x => coreBill p F L x.val + 5) :=
    h.nonleaf dim lv tags Subtype.val (fun x => Classical.choice (has_plan x.property)) w y
      (fun s x => k s x.val) (fun s x => h' s x.val) (fun s x => v' s x.val)
  have sing : AtStage (D.cut leaf) (onCut CutNode.rel leaf) M b (i+8)
      (fun x => coreBill p F L x.val + 5) := by
    have v : Fintype.card Unit ≤ b.tags := by
      rw [Fintype.card_unit]
      exact (by decide : 1 ≤ 5).trans (reserveTags_le tags)
    have t := AtStage.finite (i := i+7) (dim.trans lv) v (allOf P Unit) Eq M (fun _ => rfl)
    refine t.rename (fun _ => ()) (fun _ _ _ => trivial) (fun _ _ _ => by omega) ?_
    exact fun s x y a b _ => Fragment.leaf (x := x.val.forget) (y := y.val.forget)
      x.property y.property ((k s x.val a).trans (k s y.val b).symm)
  have a := AtStage.casesOf (f := fun x => coreBill p F L x + 5) (dim.trans lv) leaf sing non
  exact Tiered.mono a le_rfl le_rfl (fun x => coreBill_finish x)

#print axioms CorePrice.rule

end
end SCG.Hardy
