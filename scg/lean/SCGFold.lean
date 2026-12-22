import SCGSheet

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable {a b c d : List (Dart V)} {A : Set V} {x' y' : Dart V → Bit}


theorem Sym.back (g : G.Sym x) (a : List (Dart V)) : tot x (G.backList a) = tot x a := by
  rw [backList,tot_map,show x ∘ G.mate = x from funext g,tot_reverse]

theorem Sym.seam (g : G.Sym x) (h : G.Sym y) (a : List (Dart V)) :
    inter x y (a ++ G.backList a) = dot x y a := by
  rw [inter_cat,backList,inter_map,tot_map,show x ∘ G.mate = x from funext g,
    show y ∘ G.mate = y from funext h,inter_rev,tot_reverse,← inter_flip,← add_assoc,twice,zero_add]

theorem Sym.fold (g : G.Sym x) (h : G.Sym y) (a b : List (Dart V)) :
    inter x y (a ++ G.backList a ++ b) = dot x y a + inter x y b := by
  rw [inter_cat,g.seam h,tot_cat,g.back,twice,zero_mul,add_zero]

namespace Sheet
variable [Fintype V]

theorem fold (d : G.Sheet s (a ++ G.backList a ++ b)) : G.Sheet s b := by
  refine ⟨d.full,(List.nodup_append.mp d.nd).2.1,fun _ k => d.right k,?_,?_,?_⟩
  · intro p z
    refine (List.mem_append.mp (d.out p z)).resolve_left ?_
    intro h
    apply z.2
    apply d.left
    rcases List.mem_append.mp h with l|r
    · exact List.mem_append_right _ (mem_backList.mpr (by rwa [flip_flip]))
    exact List.mem_append_left _ (mem_backList.mp r)
  · intro x g
    have w := d.zero g
    rwa [tot_cat,tot_cat,g.symm.back,twice,zero_add] at w
  intro A x y u v w
  have eq : dot x y a = dot u v a :=
    tot_congr fun _ z => w.product (d.left (List.mem_append_left _ z))
  have k := d.pair _ _ _ _ _ w
  rwa [w.fst.symm.fold w.snd.symm,w.third.symm.fold w.fourth.symm,
    eq,add_add_add_comm,twice,zero_add] at k

theorem fold_one (d : G.Sheet s (p :: q :: a)) (e : G.mate p = q) : G.Sheet s a := by
  subst q
  exact fold (a := [p]) d

theorem strip (d : G.Sheet s (a ++ b ++ c)) (e : G.backList a = b) : G.Sheet s c := by
  subst b
  exact d.fold

theorem zip (l : G.Sheet s (a ++ b)) (r : G.Sheet t (c ++ d))
    (e : G.backList b = c) (k : Disjoint s t) : G.Sheet (s ∪ t) (a ++ d) := by
  subst c
  exact l.sew r k

theorem join (l : G.Sheet s a) (r : G.Sheet t b) (k : Disjoint s t) :
    G.Sheet (s ∪ t) (a ++ b) :=
  (show G.Sheet s (a ++ []) by simpa).sew r k

theorem nil (reg : G.Full) : G.Sheet (∅ : Set V) [] := by
  refine ⟨reg,by simp,by simp,fun _ h => (Set.notMem_empty _ h.1).elim,fun _ => rfl,?_⟩
  intro A x y u v w
  simp [inter,regionSum]

theorem vertex (reg : G.Full) (v : V) (i j k : Slot) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    G.Sheet {v} [(v,i),(v,j),(v,k)] := by
  apply Disc.sheet
  refine Disc.singleton reg ⟨by simp [a,b,c],?_⟩
  rintro ⟨w,l⟩
  simp [Out]
  constructor
  · rintro (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> exact ⟨rfl,reg _⟩
  rintro ⟨rfl,_⟩
  have perm : ∀ i j k l : Slot, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  simpa using perm i j k l a b c

#print axioms fold
#print axioms vertex
end Sheet

end
end SCG.Graph
