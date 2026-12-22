import HardyGM.Rim
import HardyGM.Pair

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

local notation "𝕀" => unitInterval
variable {X : Type} [TopologicalSpace X] {f : Fin 2 → ℂ → X}
  {m : ℕ} {i j : Fin 2} {x y : ℂ}

/-- A surface presented by two polygons. Only corners can be identified
within a single polygon, and coincidences along open sides match the full half-edge. -/
structure Charts (m : ℕ) (f : Fin 2 → ℂ → X) : Prop where
  pos : 0 < m
  cont : ∀ i, ContinuousOn (f i) disk
  onto : ∀ u, ∃ i z, z ∈ disk ∧ f i z = u
  locked : ∀ i j x y, x ∈ discInt disk → y ∈ disk → f i x = f j y → i = j ∧ x = y
  edge : ∀ i j (a : Fin m × Bool) (u : 𝕀) y, u ≠ 0 → y ∈ disk → f i (walk a u) = f j y →
    (i = j ∧ walk a u = y) ∨ (i ≠ j ∧
      ∃ b : Fin m × Bool, walk b u = y ∧ ∀ t, f i (walk a t) = f j (walk b t))

def swap (e e' d : Bool) := if e = e' then d else !d

theorem flip_turn (e e' d : Bool) (t : 𝕀) :
    flp e e' (turn d t) = turn (swap e e' d) t := by
  cases e <;> cases e' <;> cases d <;> simp [flp,turn,swap]

variable {a b n : ℕ} {g : ℕ × ℂ → X}

theorem slot_len (a b n : ℕ) (i : Fin 2) :
    (modelW a b n i).length = 2*n+2 := modelW_len (by omega)

theorem slot_dsk (a b n : ℕ) (i : Fin 2) {x} (p : x ∈ disk) :
    (i.val,x) ∈ Dsk (modelW a b n) := by
  have k : 0 < (modelW a b n i).length := (slot_len a b n i).symm ▸ Nat.succ_pos _
  exact ⟨List.ne_nil_of_length_pos k,mem_closedBall_zero_iff.mp p⟩

theorem slot_walk (a b : ℕ) (i : Fin 2) (d : Fin (2*n+2) × Bool) (t : 𝕀) :
    (i.val,walk d t) = spt (modelW a b n) i d.1 (turn d.2 t) := by
  unfold spt walk
  rw [slot_len]

theorem charts_model (h : Presents (modelW a b n) g) :
    Charts (2*n+2) (fun i x => g (i,x)) := by
  let W := modelW a b n
  refine ⟨by omega,fun i => ?_,fun u => ?_,fun i j x y hx hy eq => ?_,
    fun i j d u y q hy eq => ?_⟩
  · exact h.1.comp (f := fun z => (i.val,z)) (by fun_prop)
      (fun x hx => slot_dsk _ _ _ i hx)
  · obtain ⟨⟨k,z⟩,⟨r,p⟩,t⟩ := h.2.1.symm ▸ (show u ∈ univ from mem_univ _)
    have l : k ≤ 1 := modelW_slot r
    exact ⟨⟨k,by omega⟩,z,mem_closedBall_zero_iff.mpr p,t⟩
  · have w := (h.2.2 _ (slot_dsk _ _ _ i hx.1) _ (slot_dsk _ _ _ j hy)).mp eq
    have z := (PRel.eq_of_lt w (disk_int.mp hx)).symm
    exact ⟨Fin.ext (congrArg Prod.fst z),congrArg Prod.snd z⟩
  have hx : walk d u ∈ disk := mem_closedBall_zero_iff.mpr (walk_norm ..).le
  have w := (h.2.2 _ (slot_dsk _ _ _ i hx) _ (slot_dsk _ _ _ j hy)).mp eq
  have pp : d.1.val < (W i.val).length := d.1.isLt.trans_eq (slot_len a b n i).symm
  obtain ⟨k,e,l⟩ : ∃ k e, (W i.val)[d.1.val]? = some (k,e) := by
    let t := (W i.val)[d.1.val]'pp
    exact ⟨t.1,t.2,List.getElem?_eq_getElem pp⟩
  rw [slot_walk] at w
  have hp := model_paired a b n
  rcases PRel.eq_or_stp hp l (turn_open d.2 q) w with z|z
  · rw [←slot_walk] at z
    exact Or.inl ⟨Fin.ext (congrArg Prod.fst z.symm),congrArg Prod.snd z.symm⟩
  obtain ⟨j',p,e',l',r,w'⟩ := stp_of_side hp l (turn_open d.2 q) z
  obtain rfl : j' = j.val := (congrArg Prod.fst w').symm
  have k' : i ≠ j := by
    rintro rfl
    exact r (Prod.ext rfl (unique_letter l l'))
  have p' : p < 2*n+2 := (lt_length l').trans_eq (slot_len a b n j)
  let c : Fin (2*n+2) × Bool := (⟨p,p'⟩,swap e e' d.2)
  have right (t : 𝕀) : (j.val,walk c t) = spt W j p (flp e e' (turn d.2 t)) := by
    rw [flip_turn]
    exact slot_walk a b j c t
  refine Or.inr ⟨k',c,congrArg Prod.snd ((right u).trans w'.symm),fun t => ?_⟩
  have mem {c : Fin (2*n+2) × Bool} : walk c t ∈ disk :=
    mem_closedBall_zero_iff.mpr (walk_norm ..).le
  apply (h.2.2 _ (slot_dsk _ _ _ i mem) _ (slot_dsk _ _ _ j mem)).mpr
  apply Relation.EqvGen.rel
  exact stp_iff.mpr ⟨_,_,_,_,_,_,_,_,l,l',r,turn_mem _ _,slot_walk a b i d t,right t⟩

#print axioms charts_model

end Rates.Polygon
end
end SCG.Hardy
