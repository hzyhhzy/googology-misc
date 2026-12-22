import GM.Ports

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
namespace Routes
variable {d e : Dart V} {f : Fan G {r}ᶜ v}

def strip (f : Fan G {r}ᶜ v) (d : Dart V) :=
  {w | w ≠ v ∧ ∃ k, f.Lead (w,k) d}

omit [Fintype V] in
theorem next (f : Fan G {r}ᶜ v) (h : f.Lead e d) (b : (G.mate e).1 ≠ r) :
    (G.mate e).1 ∈ strip f d := by
  obtain ⟨⟨u,k⟩,c,a⟩ := h.through b
  exact ⟨(f.internal (by rw [f.toFlow.flip,h.pos]) b).1,k,by rw [← c]; exact a⟩

omit [Fintype V] in
theorem run (h : f.Lead e d) (b : e.1 ≠ v) {P : V → Prop}
    (l : ∀ x ∈ strip f d, ∀ y ∈ strip f d, G.Adj x y → P x → P y) (u : P e.1) :
    P d.1 := by
  induction h with
  | out => exact u
  | @step e q d m z y h ih =>
    have k : (G.mate e).1 ≠ r := y.symm ▸ h.src
    have a : e.1 ∈ strip f d := ⟨b,e.2,.step m z y h⟩
    have t := next f (.step m z y h) k
    rw [y] at t
    exact ih t.1 l (l _ a _ t ⟨e.2,y⟩ u)

omit [Fintype V] in
theorem joined (h : (strip f d).Nonempty) : Joined G.Adj (strip f d) := by
  refine ⟨h,?_⟩
  rintro P step x ⟨a,i,g⟩ u y ⟨b,k,t⟩
  have z : P d.1 := run g a step u
  by_contra w
  exact (run t b (P := fun x => ¬P x)
    (fun _ m _ n e k j => k (step _ n _ m e.symm j)) w) z

omit [Fintype V] in
theorem separate (h : d ≠ e) : Disjoint (strip f d) (strip f e) := by
  apply disjoint_left.mpr
  rintro w ⟨a,i,g⟩ ⟨_,k,t⟩
  have eq : (w,i) = (w,k) := f.same g.src a rfl (g.pos.trans t.pos.symm)
    (by rw [g.pos]; decide)
  exact h (g.unique (eq.symm ▸ t))

omit [Fintype V] in
theorem arm (h : f.Lead (v,i) (G.mate (r,j))) :
    Arm G v r (N G v i) (N G r j) (strip f (G.mate (r,j))) := by
  have o := h.dest
  refine ⟨fun b => b.1 rfl,?_,?_⟩
  · rintro ⟨_,k,u⟩
    exact u.src rfl
  by_cases e : N G v i = r
  · have t := h.ends (fun n => n e)
    refine Or.inl ⟨e,congrArg Prod.fst t,eq_empty_of_forall_notMem ?_⟩
    rintro w ⟨a,k,u⟩
    have m : (G.mate (r,j)).1 = v := congrArg Prod.fst t
    exact (run u a (P := (· ≠ v)) (fun _ _ _ d _ _ => d.1) a) m
  have c := next f h e
  exact Or.inr ⟨c,⟨run (h.through e).choose_spec.2
    ((h.through e).choose_spec.1.symm ▸ c.1)
    (P := (· ≠ v)) (fun _ _ _ d _ _ => d.1) ((h.through e).choose_spec.1.symm ▸ c.1),
    (G.mate (r,j)).2,.out o⟩,joined ⟨_,c⟩⟩

end Routes

theorem Sound.paths (g : Sound G) (ne : v ≠ r) : ∃ σ, paths G v r σ := by
  obtain ⟨f⟩ := g.link.fan (s := {r}ᶜ) ne (y := r) (fun n => n rfl)
    (by rw [width_compl,g.full.single])
  have out (i : Slot) : G.Out {r}ᶜ (G.mate (r,i)) :=
    ⟨g.ne r i,by rw [G.flip];exact fun n => n rfl⟩
  choose t c using fun i => f.from_root (out i)
  have u : Function.Injective t := by
    intro i j e
    have a := c i
    rw [e] at a
    exact congrArg Prod.snd (G.flip.injective (a.unique (c j)))
  let q : Spin := Equiv.ofBijective t ⟨u,Finite.surjective_of_injective u⟩
  refine ⟨q.symm,fun i => Routes.strip f (G.mate (r,q.symm i)),?_,?_⟩
  · intro i
    have a := c (q.symm i)
    change f.Lead (v,q (q.symm i)) _ at a
    rw [q.apply_symm_apply] at a
    exact Routes.arm a
  exact fun _ _ diff => Routes.separate (G.flip.injective.ne
    (fun d => diff (q.symm.injective (congrArg Prod.snd d))))

#print axioms Sound.paths

end Cubic

end
end SCG.GMT
