import SCGStar
import SCGNext

/-! Countable codes and the equality of the two bad-sequence ranks.
The assumption of well-foundedness is explicitly tracked. -/
namespace SCG
noncomputable section

namespace Graph
variable {V W : Type} {G : Graph V} {H : Graph W}

theorem mate_inj : Function.Injective (mate (V := V)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  congr

instance [Finite V] : Finite (Graph V) := Finite.of_injective _ mate_inj

def darts (e : V ≃ W) : Dart V ≃ Dart W := e.prodCongr (Equiv.refl Slot)

def rename (G : Graph V) (e : V ≃ W) : Graph W where
  mate q := darts e (G.mate ((darts e).symm q))
  flip := by intro q; simp

theorem used_renamed (G : Graph V) (e : V ≃ W) (q : Dart W) :
    (G.rename e).Used q ↔ G.Used ((darts e).symm q) := by
  unfold Used
  rw [← (darts e).symm.injective.ne_iff (x := (G.rename e).mate q)]
  simp [rename]

theorem Simple.rename (s : G.Simple) (e : V ≃ W) : (G.rename e).Simple := by
  constructor
  · intro p h eq
    apply s.noLoop _ ((G.used_renamed e p).mp h)
    change e _ = p.1 at eq
    exact e.eq_symm_apply.mpr eq
  · intro w i j h k eq
    exact s.noParallel (e.symm w) i j ((G.used_renamed e _).mp h)
      ((G.used_renamed e _).mp k) (e.injective eq)

theorem top_rename (G : Graph V) (e : V ≃ W) : G.Top (G.rename e) := by
  have move (p : Dart V) : (G.rename e).Used (darts e p) ↔ G.Used p := by
    simp [used_renamed]
  refine ⟨e,⟨{
    inj := e.injective
    arc := fun q p => q = darts e p ∧ G.Used p
    used := ?_
    unique := ?_
    distinct := ?_
    reverse := ?_
    branch := ?_
    turn := ?_
  }⟩⟩
  · rintro _ p ⟨rfl,h⟩
    exact ⟨(move p).mpr h,h⟩
  · rintro q p r ⟨h,_⟩ ⟨k,_⟩
    exact (darts e).injective (h.symm.trans k)
  · rintro w i j p ⟨h,_⟩ ⟨k,_⟩
    exact congrArg Prod.snd (h.trans k.symm)
  · rintro _ p ⟨rfl,h⟩
    exact ⟨by simp [rename],(G.used_mate p).mpr h⟩
  · rintro v ⟨u,i⟩
    simp [darts,eq_comm, and_comm]
  · intro w _ _ h
    exact (h (e.surjective w)).elim

@[simp] theorem rename_symm (G : Graph V) (e : V ≃ W) :
    (G.rename e).rename e.symm = G := by
  have ds : darts e.symm = (darts e).symm := rfl
  have same : (G.rename e |>.rename e.symm).mate = G.mate := by
    funext p
    simp [rename,ds]
  exact mate_inj same

theorem rename_top (G : Graph V) (e : V ≃ W) : (G.rename e).Top G := by
  simpa only [rename_symm] using (G.rename e).top_rename e.symm

end Graph

abbrev Code := Σ n : ℕ, Graph (Fin n)
abbrev SimpleCode := {x : Code // x.2.Simple}
def subcubic (x y : Code) := x.2.Top y.2
def simple (x y : SimpleCode) := subcubic x.val y.val

example : Countable Code := inferInstance
example : Countable SimpleCode := inferInstance

def code {V : Type} [Fintype V] (G : Graph V) : Code :=
  ⟨_,G.rename (Fintype.equivFin V)⟩

theorem code_iff {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) :
    subcubic (code G) (code H) ↔ G.Top H := by
  constructor
  · intro h
    exact ((G.top_rename _).trans h).trans (H.rename_top _)
  · intro h
    exact ((G.rename_top _).trans h).trans (H.top_rename _)

def stars (x : Code) : SimpleCode :=
  ⟨code x.2.star,x.2.simple_star.rename _⟩

theorem reflects_stars (x y : Code) (h : simple (stars x) (stars y)) : subcubic x y :=
  Graph.star_reflects ((code_iff _ _).mp h)

theorem reflects_wf {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (reflect : ∀ x y, s (f x) (f y) → r x y)
    (wf : IsWellFounded _ (Next s)) : IsWellFounded _ (Next r) := by
  refine ⟨Subrelation.wf ?_ (InvImage.wf (List.map f) wf.wf)⟩
  rintro t a ⟨x,rfl,h⟩
  refine ⟨f x,rfl,?_⟩
  intro y hy hxy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact h z hz (reflect z x hxy)

theorem wf_iff : IsWellFounded _ (Next subcubic) ↔ IsWellFounded _ (Next simple) :=
  ⟨reflects_wf Subtype.val (fun _ _ h => h), reflects_wf stars reflects_stars⟩

theorem mot_simple (wf : IsWellFounded _ (Next subcubic)) :
    letI := wf
    letI := wf_iff.mp wf
    mot subcubic = mot simple := by
  letI := wf_iff.mp wf
  exact le_antisymm (reflects_mot stars reflects_stars)
    (reflects_mot Subtype.val (fun _ _ h => h))

#print axioms code_iff
#print axioms wf_iff
#print axioms mot_simple

end
end SCG
