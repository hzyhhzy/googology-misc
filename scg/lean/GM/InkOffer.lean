import GM.InkMotion
import GM.InkWqo
import GM.CoreTangles

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open Set SCG.Graph
namespace Ink
variable {X Z : Set (CutNode p)} {n : ℕ}

open SCG.Buchholz Paint.Pivot Halls.Marked

def switches (Y : Family P (CutNode p)) : Family P (CutNode p) where
  on s x := Y.on s x ∧ ∃ u : Spin, Flip u ∧ Y.on s (turn u x)
  grow := by
    rintro s t x h ⟨a,u,z,b⟩
    exact ⟨Y.grow h a,u,z,Y.grow h b⟩

def supply (Y : Family P (CutNode p)) : Family P (Ink p) :=
  (switches Y).send marked (fun _ => True)

theorem supply_at {v : CutNode p} (h : (switches Y).on s v) :
    (supply Y).on s (marked v) := ⟨v,h,trivial,rfl⟩

theorem back {u : Spin} (z : Flip u) : Flip u.symm := by
  rcases z with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem offer (z : j ≤ 3) (e : Light Y CutNode.rel) :
    Offer (action p) (available Y) (supply Y) := by
  refine ⟨compat p,high_iff.mpr (ink_bound e.fixed),?_,?_,?_⟩
  · have le : κo j ≤ Ω₃ := by
      rcases z.eq_or_lt with rfl|v
      · exact le_rfl
      exact (level_lt v).le
    let g := Meter.ofLight e
    let h : Meter Y CutNode.rel Ω₃ := ⟨g.rank,fun s => (g.cap s).trans le,
      fun _ => Hull.cardinal (Ω_pos _) _⟩
    let w : Meter (switches Y) CutNode.rel Ω₃ := h.weak (fun _ _ d => d.1)
    exact ⟨w.send (f := marked) (fun _ _ c => marked.inj c) _ (fun _ _ _ _ h => h)⟩
  · rintro s _ ⟨v,_,_,rfl⟩
    trivial
  rintro s _ ⟨v,⟨a,u,t,b⟩,_,rfl⟩
  refine ⟨u,t,supply_at (v := turn u v) ⟨b,u.symm,back t,?_⟩⟩
  rwa [undo]

#print axioms offer

end Ink

end
end SCG.GMT
