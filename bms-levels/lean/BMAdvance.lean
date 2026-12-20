import BMWidth
/-! One iteration. The reference variant selects an external witness.
The fast variant always uses the actual column, inserting a separator
on demand if the high-row guard requires one. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}



def choice (X C G : Table h) (d : Nat) :=
  if G.root+d*G.w < X.n then X.external C G.root else X

def repairAt (P X C G : Table h) (d : Nat) :=
  if G.top = 1 then P.deleteStrip G d
  else P.edited X (X.choice C G d) G d

def fastAt (P X G : Table h) (d : Nat) :=
  if G.top = 1 then P.deleteStrip G d
  else if P.guarded G.root G.top (P.retain X X G d) then
    (P.separate G.root G.top (P.splitEnd G.root G.top)).stitch (X.quotient G d) G.root
  else P.edited X X G d

def advance (P : Table h) (fixed : Bool) : Table h :=
  let X := P.take P.failure
  let C := X.critical
  let G := C.lower.run.2
  let d := C.copies G
  if fixed then P.repairAt X C G d else P.fastAt X G d

theorem Pivot.select (w : Pivot P X C G d) (hs : 1 < G.top) :
    Reference P X (X.choice C G d) C G d := by
  rcases Nat.eq_or_lt_of_le w.left with eq|lt
  · rw [choice,if_neg (by have := w.n;omega)]
    exact ⟨⟨w,hs,.refl _,w.steps,fun _ => rfl⟩,by omega⟩
  rw [choice,if_pos (by rw [w.n];exact lt)]
  have v := external_correct w.steps G.root
  exact ⟨⟨w,hs,v.first,v.second,by omega⟩,fun _ => v⟩

theorem Pivot.repair (w : Pivot P X C G d) {e : Nat → Nat} (book : Book P e f) :
    ∃ Z a s p q, Edit P (P.repairAt X C G d) X Z C G d a s p q := by
  by_cases hs : G.top = 1
  · rw [repairAt,if_pos hs]
    exact ⟨_,_,_,_,_,(w.strip_at hs).edit⟩
  rw [repairAt,if_neg hs]
  have pos : 0 < G.top := w.live
  exact ⟨_,_,_,_,_,(w.select (by omega)).edit book⟩

structure Progress [Rank h] (P Q : Table h) : Prop where
  ordinary : Q.Ordinary
  bigger : P ≺ₗ Q
  sameRank : P ≈ʳ Q
  width : Q.n ≤ 2*P.n+1

variable [R : Rank h]


theorem Edit.progress (w : Edit P Q X Z C G d a s p q) : Progress P Q := by
  have width : Q.n ≤ 2*P.n+1 := by
    have := w.slot.size
    have := w.span.2.2.2
    have := w.width
    have := w.beginX.le
    omega
  rcases w.kind with ⟨hs,ea,es,ep,eq,ez⟩|⟨_,ea,es,ep,eq,ref⟩
  · have s : Stripped P Q X C G d := ⟨w.toPivot,hs,by
      have l := w.slot;rw [eq,ea,es,ep] at l;exact l⟩
    exact ⟨w.result,s.up,s.rank,width⟩
  have r : Adjusted P Q X Z C G d :=
    ⟨ref.toAction,by have l := w.slot;rw [ea,es,ep,eq] at l;exact l,w.fresh⟩
  exact ⟨w.result,r.bigger,r.rank,width⟩

theorem Pivot.fast (w : Pivot P X C G d) : Progress P (P.fastAt X G d) := by
  by_cases hs : G.top = 1
  · rw [fastAt,if_pos hs]
    exact (w.strip_at hs).edit.progress
  have pos : 0 < G.top := w.live
  have state : Action P X X C G d := ⟨w,by omega,.refl _,w.steps,fun _ => rfl⟩
  have span := w.extent.2.2
  have len := w.beginX.le
  rw [fastAt,if_neg hs]
  split
  · rename_i enabled
    have r := state.shield (fun cap => Bool.false_ne_true
      (((unguarded w.live.pos).mpr cap).symm.trans enabled))
    exact ⟨r.ordinaryQ,r.bigger,r.rank,
      by have := r.slot.size;have := r.cutA.len;omega⟩
  rename_i disabled
  have r := state.rewrite ((unguarded w.live.pos).mp (Bool.eq_false_iff.mpr disabled))
  exact ⟨r.ordinaryQ,r.bigger,r.rank,by have := r.slot.size;omega⟩

theorem fast_progress (o : P.Ordinary) (bad : ¬P.Standard) :
    Progress P (P.advance false) := (o.pivot bad).fast

end BM.Table
