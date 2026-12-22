import HardyTameProfile

namespace SCG.Hardy
open scoped Classical
noncomputable section


open Upper Graph Incidence
variable {P G : ℕ → ℕ} {p r : ℕ}

def FasterConnected (P : ℕ → ℕ) :=
  ∃ r, ∀ p, Tiered (allOf single (Connected p)) connectedRel (fun _ => 0)
    (P p) (pulse r (p+1)) (fun x => pulse r (p+x.n+1))

def fastBag (r t : ℕ) := 3^t*(pulse r (t+1) + 3*t + 21)

open Tame in
theorem fastBag_tame (r : ℕ) : Tame (fastBag r) :=
  ((const 3).pow var).mul (((phase r).add ((const 3).mul var)).add (const 21))

theorem connected_faster {n d : ℕ}
    (h : Tiered (allOf single (Connected p)) connectedRel (fun _ => 0)
      n d (fun x => pulse r (p+x.n+1))) :
    Tiered (allOf single (Free p)) (excluded p) (fun _ => 0) (n+14) (d+3*n+55)
      (fun x => fastBag r (p+cost x.val)) := by
  let I : Free p → Type := fun x => Component x.val.val.2
  letI : ∀ x, Fintype (I x) := fun _ => Fintype.ofFinite _
  refine Tiered.bag h I onePart (fun _ _ _ _ => trivial) ?_ ?_
  · intro s x _
    have v := (components_le x).trans (Nat.le_add_left _ p)
    exact bag_weight v (fun i => pulse.mono r (Nat.succ_le_succ (Nat.add_le_add_left (piece_le x i) p)))
  intro s x y _ _ f inj ok
  have g (i : I x) :
      Nonempty (Minor (Upper.pieces x i).graph.Adj (Upper.pieces y (f i)).graph.Adj) := by
    obtain ⟨a,⟨m⟩⟩ := ok i
    exact ⟨Cabling.minor m⟩
  exact ⟨Pieces.assemble (Upper.pieces x) (Upper.pieces y) f (fun i => (g i).some) inj⟩


theorem FasterConnected.free (u : FasterConnected P) (h : Tame P) :
    FasterFree (fun p => P p+14) := by
  obtain ⟨r,v⟩ := u
  have c := (((Tame.phase r).add ((Tame.const 3).mul h)).add (Tame.const 55))
  obtain ⟨k,i,j⟩ := Tame.both c (fastBag_tame r)
  exact ⟨k,fun p => Tiered.mono (connected_faster (v p)) le_rfl (i _) (fun _ => j _)⟩

def FasterCores (P : ℕ → ℕ) :=
  ∃ G F, Tame G ∧ TameOn F ∧ ∀ p, 5 ≤ p → CorePrice p (P p) (G p) (F p)

def countSteps : ℕ → ℕ
  | 0 => 0
  | i+1 => 1+countSteps i+1+9+1+1+countSteps i+1

theorem count_profile (f : Amplifier) (i : ℕ) :
    ((cutProfile f).iter i).steps = countSteps i := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [Profile.iter,Profile.lower,Profile.stratum,countSteps]
    change 1+((cutProfile f).iter i).steps+1+9+1+1+((cutProfile f).iter i).steps+1 = _
    rw [h]

def fixedStages := countSteps 3+7

theorem stage_eq (f : Amplifier) : stages f = fixedStages :=
  congrArg (fun n => n+7) (count_profile f 3)
def connLayer (P : ℕ → ℕ) (p : ℕ) := Allowance.cap 3 reserveTags (P p) fixedStages
def freeLayer (P : ℕ → ℕ) (p : ℕ) := connLayer P p+14

theorem Tame.connLayer (h : Tame P) : Tame (SCG.Hardy.connLayer P) :=
  Allowance.tame_cap 3 reserveTags fixedStages h

theorem Tame.freeLayer (h : Tame P) : Tame (SCG.Hardy.freeLayer P) :=
  h.connLayer.add (Tame.const 14)

theorem Poly.freeLayer (h : Poly P) : Poly (SCG.Hardy.freeLayer P) :=
  (Allowance.poly 3 reserveTags fixedStages h).add (Poly.const 14)

theorem FasterCores.conn_aux (u : FasterCores P) (h : Tame P)
    (s : ℕ) (w : ∀ F, stages F = s) :
    FasterConnected (fun p => Allowance.cap 3 reserveTags (P p) s) := by
  obtain ⟨G,F,c,z,v⟩ := u
  obtain ⟨k,a⟩ := (z.cut.iter 3).charge
  have w' := Allowance.tame_initial 3 reserveTags s h c
  obtain ⟨i,b,d⟩ := Tame.both w' (Tame.phase k)
  refine ⟨i,fun p => ?_⟩
  have q : CorePrice p (P p) (G p) (F p) := by
    by_cases t : 5 ≤ p
    · exact v p t
    exact CorePrice.small (Nat.le_of_not_gt t)
  have e := q.connected
  rw [w (F p)] at e
  exact Tiered.mono e le_rfl (b p) (fun x => (a p (p+x.n) (Nat.le_add_right ..)).trans (d _))

theorem FasterCores.connected (u : FasterCores P) (h : Tame P) :
    FasterConnected (connLayer P) := u.conn_aux h fixedStages stage_eq

theorem FasterCores.free (u : FasterCores P) (h : Tame P) :
    FasterFree (freeLayer P) := (u.connected h).free h.connLayer

theorem FasterCores.growth (u : FasterCores P) (h : Poly P) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      PolyEq scg hardy ∧ PolyEq sscg hardy :=
  (u.free h.elem.tame).growth h.freeLayer

theorem UniformCores.faster (u : UniformCores) : ∃ P, Poly P ∧ FasterCores P := by
  obtain ⟨P,G,F,h,c,_,d⟩ := u
  exact ⟨P,h,G,_,c.tame,TameOn.fixed F,d⟩

#print axioms FasterCores.growth
#print axioms UniformCores.faster

end
end SCG.Hardy
