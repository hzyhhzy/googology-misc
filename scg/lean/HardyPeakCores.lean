import HardyCapacity
import HardyTameCores

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}

open Graph SocketCode
variable {p : ℕ} {F : Amplifier} {H : ℕ → ℕ}

def peak (x : LargeCore p) := x.parent.size

/-- Only a strict increase of the parent size ever needs to be paid.
    The labels retain their original relation, including on old clocks. -/
def PeakCore (p n c : ℕ) (F : Amplifier) : Prop :=
  ∀ {j : ℕ}, j ≤ 3 → ∀ {P : Frame j} (Y : Family P (CutNode p)) (M : P.Pt → ℕ)
    (L : Envelope), Rooted Y CutNode.rel M (chargeAt CutNode.size L) →
    Tiered (LargeCore.active Y) (Records LargeCore.relates peak) M n c
      (fun x => F (p+peak x)*L (peak x))

def PeakCores (H : ℕ → ℕ) : Prop :=
  ∃ G F, Tame G ∧ TameOn F ∧ ∀ p, 5 ≤ p → PeakCore p (H p) (G p) (F p)

def peakOverhead : Amplifier :=
  let k := SocketCode.elementary.choose
  ⟨⟨fun t => 3*tower k t+6,fun _ _ e => Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (tower.rise k e)) 6,fun _ => by omega⟩,
    ((Tame.const 3).mul (Tame.scale k)).add (Tame.const 6)⟩

theorem peak_room (p t : ℕ) (L : Envelope) :
    F (p+t)*L t + 3*(coreLimit t+1)+2 ≤ (peakOverhead.mul F) (p+t)*L t := by
  let a := F (p+t)*L t
  have h : 0 < a := Nat.mul_pos (F.pos _) (L.pos _)
  let k := SocketCode.elementary.choose
  have z : coreLimit t ≤ tower k (p+t) :=
    (SocketCode.elementary.choose_spec t).trans (tower.rise _ (Nat.le_add_left ..))
  change a+_+_ ≤ (3*tower k (p+t)+6)*F (p+t)*L t
  rw [Nat.mul_assoc]
  change _ ≤ (3*tower k (p+t)+6)*a
  have m := Nat.mul_le_mul_left (3*tower k (p+t)+5) h
  rw [show 3*tower k (p+t)+6 = (3*tower k (p+t)+5)+1 from rfl,Nat.succ_mul (3*tower k (p+t)+5) a]
  omega

theorem PeakCore.convert {c : ℕ} (u : PeakCore p n c F) :
    CorePrice p (n+7) (c+n+3*coreLimit 0+17) (peakOverhead.mul F) := by
  intro j dim P Y M L y
  have r := Tiered.records (u dim Y M L y) (core_bad p)
  exact Tiered.mono r (by omega) (by omega) (fun x => peak_room _ _ _)

theorem PeakCores.convert (u : PeakCores H) (t : Tame H) : FasterCores (fun p => H p + 7) := by
  obtain ⟨G,F,c,w,q⟩ := u
  exact ⟨_,_,((c.add t).add (Tame.const (3*coreLimit 0))).add (Tame.const 17),
    (TameOn.fixed peakOverhead).mul w,fun p h => PeakCore.convert (q p h)⟩

theorem PeakCores.growth (u : PeakCores H) (t : Poly H) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy :=
  (u.convert t.elem.tame).growth (t.add (Poly.const 7))

#print axioms PeakCores.growth

end
end SCG.Hardy
