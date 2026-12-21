import ParenGapWatch
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

namespace RepairGap
variable (w : RepairGap P U Q x j b p l f)
include w

theorem beginAt : Start f b := by
  intro i hi ib
  have := w.bx;have := w.bp;have := w.le;have := w.seg.le
  have e := w.endAt hi (by omega)
  have h := w.free hi (by omega)
  have g : f i≤p := Nat.le_of_not_gt fun a => by
    have := w.seg.twig.force e (by omega) a;omega
  obtain ⟨y,py,n,k⟩ := w.used
  by_cases be : b≤f i
  · have := e.edge (by omega : f i<y) n (by omega);omega
  omega

theorem clear (v : Tended P f) : ClearAt f j := by
  intro i hi ij
  have := w.edge;have := w.le;have := w.left
  have e := w.free hi (by omega)
  apply Nat.le_of_not_gt
  intro l
  have := (v.tree hi (by omega : i<j+1) l (by omega)).edge e w.le (by omega)
  have := w.skip;omega

theorem cutAt (v : Tended P f) : ClearAt f p := by
  apply v.clear w.seg.left
  intro hb
  have := w.seg.le;have := w.bx;have := w.le;have := w.free hb w.bx
  exact Nat.le_of_not_gt fun h => by
    have := w.seg.twig.force (w.endAt hb (by omega)) w.bp h;omega

theorem state (old : MarkedState P f c' N) : InBounds Q N := by
  have := w.bp;have := w.jb;have := w.bx;have := w.le
  have clear := w.clear old.tended
  have v : Layout Q j f c' :=
    .unchanged old (by omega) clear (fun _ hi n _ z => w.bed z (clear hi n))
      (fun _ hi n => w.fringe.earlyAux w.prov hi n)
  have use : ¬Auxiliary P b := by
    obtain ⟨y,g,n,k⟩ := w.used
    exact fun u => u.unused (by omega : b<y) n (Nat.succ_pos 0) k
  have z := v.append (Bed.single (Nat.succ_pos j) w.bound (.free w.capped)) (c := c' b)
    (fun _ hi l => old.palette.start (by omega) (by omega) w.beginAt use hi (by omega))
  apply w.fringe.toParallel.reuse old w.mq (w.cutAt old.tended) z (F := setBlock id (j+1) b)
  · constructor
    · intro i hi n;simp only [setBlock,id];split <;> omega
    intro i k hi a t
    simp only [setBlock,id];split <;> split <;> omega
  intro i _ _
  simp only [setBlock,id];split <;> rfl

end RepairGap

theorem FreeCrack.state (w : FreeCrack P x j b f) (old : MarkedState P f c' N) :
    InBounds (P.patchGap x j b) N := by
  obtain ⟨U,p,v⟩ := w.run w.capped
  rcases v.mid with ⟨rfl,_⟩|⟨e,⟨l,z⟩,r⟩
  · exact w.deleted old
  exact (show RepairGap P U _ x j b p l f from ⟨w,e,z,r,v.out⟩).state old

end BM.Table
