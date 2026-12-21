import ParenGateEdit
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem GateInput.edit (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (b : Tended P f) : GateEdit P x f (P.gateStep x Y C G d) := by
  have z := v.journey w
  have h := w.stage.live.pos
  have n := Nat.le_trans (Nat.le_of_lt w.anchor) w.le
  have fx : f G.root≤x := by
    rcases Nat.lt_or_ge (f G.root) x with l|l
    · exact Nat.le_of_lt l
    exact Nat.le_of_eq (z.inside b l).1
  have cap := v.finalCap w b.toWatched fx
  unfold gateStep
  dsimp only
  split
  · rename_i u
    exact GateEdit.trim ⟨z,u.1,rfl,u.2,lastHit.le _ _,of_decide_eq_true (lastHit.hit u.2)⟩
  rename_i nt
  have no (s : G.top=1) : P.trimCount G d=0 := Nat.eq_zero_of_not_pos fun l => nt ⟨s,l⟩
  split
  · rename_i u
    rw [u.1] at cap
    exact GateEdit.merge ⟨z,u.1,no u.1,u.2,cap,z.rowOutside b u.1 (no u.1)⟩
  rename_i nm
  have row (s : G.top=1) := And.intro (no s) (show ¬Wall P G.root x from fun e => nm ⟨s,e⟩)
  split
  · rename_i u
    exact GateEdit.project ⟨z,u.2.2,cap,fx,row,.inl ⟨u.1,u.2.1,rfl⟩⟩
  rename_i ng
  have s : 0<G.top := w.stage.live
  have act : P.selectMarked x Y C G d≠P.take x ∨ ¬Wall P G.root x := by
    by_cases eq : P.selectMarked x Y C G d=P.take x
    · right;intro wall
      apply ng
      exact ⟨by have : G.top≠1 := fun u => nm ⟨u,wall⟩;omega,eq,wall⟩
    exact .inl eq
  have out : f G.root<x := by
    apply Nat.lt_of_not_ge
    intro u
    obtain ⟨_,eq,cut⟩ := z.inside b u
    exact (act.resolve_left (fun ne => ne eq)) cut
  have sg := P.segment w.anchor w.le
  refine GateEdit.project ⟨z,sg.left,v.outside w b.toWatched out,prevWall_ge (b.endAt h n) out,
    row,.inr ⟨rfl,act.imp_right ?_⟩⟩
  intro ne
  exact Nat.lt_of_le_of_ne sg.le fun e => ne (by rw [e];exact sg.right)

def markedStep (P : Table h) :=
  let x := P.failure
  match P.opening x with
  | .inl Q => Q
  | .inr Y => P.gateStep x Y Y.critical Y.maker (Y.critical.copies Y.maker)

def Change (P : Table h) (x : Nat) (f : Nat → Nat) (Q : Table h) : Prop :=
  OpenEdit P x f Q ∨ GateEdit P x f Q

variable [R : Rank h]
theorem Change.progress (e : Change P x f Q) : Advance P Q :=
  e.elim OpenEdit.progress GateEdit.progress

include R
theorem Tended.step (b : Tended P f) (mp : P.Marked) (bad : ¬P.Standard) :
    Change P P.failure f P.markedStep := by
  have o := (Focus.find mp bad).openingSpec b.toClosedBlocks
  unfold markedStep
  dsimp only
  cases h : P.opening P.failure with
  | inl Q =>
    rw [h] at o
    exact .inl o
  | inr Y =>
    rw [h] at o
    have v : GateInput P P.failure f Y := o
    exact .inr (v.edit v.source b)

theorem Marked.firstAdvance (v : P.Marked) (bad : ¬P.seed.Standard) :
    Advance P.seed P.seed.markedStep :=
  (v.seed_spec.2.2.2.tended.step v.seed_spec.1 bad).progress

end BM.Table
