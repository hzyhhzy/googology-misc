import ParenFullCopy
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem CopyAt.fold (w : CopyAt P a m) :
    ∃ f, Fold (P.fullCopy a m 1) a m P.n (P.fullCopy a m 1).n f := by
  let d := P.n+1-a
  have b := w.le
  have f := w.pos
  have l : (P.fullCopy a m 1).n=P.n+d := w.one.len
  refine ⟨fun x => x-d,b,w.pre.le,Nat.le_refl _,?_,?_,?_,?_⟩
  · intro i h _;unfold d;omega
  · intro i _ hi;omega
  · intro i j h lt _;unfold d at *;omega
  intro i r hi hp hr
  have lo : a≤i-d := by unfold d;omega
  have u : i-d≤P.n := by omega
  by_cases early : i=P.n+1 ∧ r<m
  · rw [early.1,w.first hr early.2]
    left;refine ⟨.of_le (Nat.le_refl _) (by omega),?_⟩
    rw [show P.n+1-d=a by unfold d;omega];exact .refl _
  have eq := w.one.row lo u (by unfold d at *;omega : i-d=a → m≤r)
  change (P.fullCopy a m 1).p (i-d+d) r=move a d (P.p (i-d) r) at eq
  rw [Nat.sub_add_cancel (by unfold d;omega : d≤i)] at eq
  have c := (Chain.one P r (i-d)).pre (w.pre (k:=1)) u
  rw [eq]
  rcases Nat.lt_or_ge (P.p (i-d) r) a with lt|le
  · rw [move_lt lt];exact .inl ⟨.inl lt,c⟩
  rw [move_ge le,Nat.add_sub_cancel]
  exact .inr ⟨by have : d=P.n+1-a := rfl;omega,c⟩

theorem Detached.after (e : Pre X Q) : Detached Q X.n h X.n := by
  refine ⟨Nat.le_refl _,e.le,?_⟩
  intro i r hi hu hr hp
  by_cases hh : r≤h
  · exact .of_le hp hh
  rw [Q.above (by omega : h<r)];exact .zero _ _ _

theorem Pre.insertSlot (e : Pre X Q) (v : Pre X Y) :
    Slot (Q.stitch Y X.n) Q X.n h Y.n X.n :=
  ((Detached.after e).slot v.le (fun {_ _} o => (v.eq o.le _).symm.trans (e.eq o.le _))).flip

theorem Receipt.insert (r : Receipt Q a m X.n z) (e : Pre X Q) (w : CopyAt X a m)
    (mq : Q.Marked) (fit : X.n+z≤Q.n) [R : Rank h] :
    (Q.stitch (X.fullCopy a m 1) X.n) ≈ʳ Q := by
  obtain ⟨f,b⟩ := w.fold
  have slot := e.insertSlot (w.pre (k:=1))
  have pre := Q.stitch_pre (X.fullCopy a m 1) X.n
  have mp := slot.marked mq (by rw [pre.take_eq];exact w.mark)
  exact ⟨fold_bound ((b.extend pre).guard r slot mp mq fit).guarded,slot.back.toEmb.rank mp⟩

end BM.Table
