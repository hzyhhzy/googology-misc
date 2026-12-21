import ParenInsertFull
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

def portRule : Rule h := fun P Q c s _ _ _ =>
  ∃ a X Y t f g, (c=a ∧ s=h ∨ c=a+1 ∧ s=1) ∧ Portable X Y t ∧
    Rebase X P t a f ∧ Rebase Y Q t a g ∧ ∀ i, i≤t → f i=g i

theorem port_lifts : Lifts (portRule (h:=h)) := by
  intro P Q U V c s p q z u d j _ _ _ _ data safe _ _ lp lq _ _ _
  obtain ⟨a,X,Y,t,f,g,how,w,x,y,e⟩ := data
  have hp := lp.pos
  have hu : u≤a+1 := by have := safe.le;omega
  have hm : u=a+1 → j≤1 := by unfold Safe at safe;omega
  exact ⟨a+d,X,Y,t,_,_,by omega,w,x.front_slide lp hu hm,
    y.front_slide lq hu hm,fun i hi => congrArg (move u d) (e i hi)⟩

theorem port_bound : BaseBound (portRule (h:=h)) := by
  intro P Q c s p q z slot mp mq _ data
  obtain ⟨a,X,Y,t,f,g,how,w,x,y,e⟩ := data
  have eq : P.take a=Q.take a := by
    rcases how with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact slot.common
    exact take_same _ x.target y.target (fun _ hi _ => slot.fixed (.inl (by omega)))
  exact w.compare x y eq e mp mq

theorem Slot.portRank (slot : Slot P Q c s p q) (mp : P.Marked) (mq : Q.Marked)
    (how : c=a ∧ s=h ∨ c=a+1 ∧ s=1) (w : Portable (P.take p) (Q.take q) a) :
    P ≼ʳ Q :=
  Guard.rank (W:=portRule) (g:=0)
    ⟨slot,mp,mq,slot.ge,a,_,_,a,id,id,how,w,Rebase.id _ w.ax,Rebase.id _ w.ay,
      fun _ _ => rfl⟩ port_lifts port_bound

theorem Receipt.supply (r : Receipt Q a m X.n z) (e : Pre X Q) (w : CopyAt X a m)
    (mq : Q.Marked) (fit : X.n+z≤Q.n) (v : Pre X Y)
    (rk : Portable Y (X.fullCopy a m 1) X.n) : (Q.stitch Y X.n) ≈ʳ Q := by
  have left := e.insertSlot v
  have right := e.insertSlot (w.pre (k:=1))
  have ml := left.marked mq (by rw [(Q.stitch_pre Y _).take_eq];exact rk.mx)
  have mr := right.marked mq (by rw [(Q.stitch_pre _ _).take_eq];exact rk.my)
  refine ⟨Weak.trans ((left.trans right.flip).portRank ml mr (.inl ⟨rfl,rfl⟩) ?_)
    (r.insert e w mq fit).1,left.back.toEmb.rank ml⟩
  rw [(Q.stitch_pre Y X.n).take_eq,(Q.stitch_pre _ _).take_eq]
  exact rk

end BM.Table
