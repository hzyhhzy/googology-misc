import ParenElectionRank
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

structure Mutual (X Y : Table h) (a : Nat) : Prop where
  out : Portable X Y a
  back : Portable Y X a

namespace Mutual
theorem flip (w : Mutual X Y a) : Mutual Y X a := ⟨w.back,w.out⟩
theorem trans (w : Mutual X Y a) (v : Mutual Y Z a) : Mutual X Z a :=
  ⟨w.out.trans v.out,v.back.trans w.back⟩
theorem rank (w : Mutual X Y a) : X ≈ʳ Y := ⟨w.out.weak,w.back.weak⟩
theorem build (mx : X.Marked) (my : Y.Marked) (ax : a≤X.n) (ay : a≤Y.n)
    (old : X.take a=Y.take a)
    (eq : ∀ ⦃U V : Table h⦄ ⦃k : Nat⦄ ⦃f : Nat → Nat⦄, Chart X U a k f → Chart Y V a k f →
      U.take (a+k)=V.take (a+k) → U.Marked → V.Marked → U ≈ʳ V) : Mutual X Y a :=
  ⟨⟨mx,my,ax,ay,old,fun _ _ _ _ x y bg m n => (eq x y bg m n).1⟩,
   ⟨my,mx,ay,ax,old.symm,fun _ _ _ _ y x bg n m => (eq x y bg.symm m n).2⟩⟩

theorem earlier (w : Mutual X Y b) (e : a≤b) : Mutual X Y a := by
  have v := w.out
  apply build v.mx v.my (Nat.le_trans e v.ax) (Nat.le_trans e v.ay) (same_pre v.old e)
  intro U V k f x y bg mu mv
  have q := x.common y bg v.old e v.ax v.ay
  have c := x.through e v.ax
  have d := y.through e v.ay
  exact ⟨w.out.compare c d q (fun _ _ => rfl) mu mv,w.back.compare d c q.symm (fun _ _ => rfl) mv mu⟩
end Mutual

def portableRule : Rule h := fun P Q c s _ _ _ =>
  ∃ a X Y t f g, (c=a ∧ s=h ∨ c=a+1 ∧ s=1) ∧ Mutual X Y t ∧
    Rebase X P t a f ∧ Rebase Y Q t a g ∧ ∀ i, i≤t → f i=g i

theorem portable_lifts : Lifts (portableRule (h:=h)) := by
  intro P Q U V c s p q z u d j _ _ _ _ data safe _ _ lp lq _ _ _
  obtain ⟨a,X,Y,t,f,g,how,w,x,y,e⟩ := data
  have hp := lp.pos
  have hu : u≤a+1 := by have := safe.le;omega
  have hm : u=a+1 → j≤1 := by unfold Safe at safe;omega
  exact ⟨a+d,X,Y,t,_,_,by omega,w,x.front_slide lp hu hm,
    y.front_slide lq hu hm,fun i hi => congrArg (move u d) (e i hi)⟩

theorem portable_bound : BaseEqual (portableRule (h:=h)) := by
  intro P Q c s p q z slot mp mq _ data
  obtain ⟨a,X,Y,t,f,g,how,w,x,y,e⟩ := data
  have eq : P.take a=Q.take a := by
    rcases how with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact slot.common
    exact take_same _ x.target y.target (fun _ hi _ => slot.fixed (.inl (by omega)))
  exact ⟨w.out.compare x y eq e mp mq,w.back.compare y x eq.symm (fun i hi => (e i hi).symm) mq mp⟩

theorem Slot.mutualRank (slot : Slot P Q c s p q) (mp : P.Marked) (mq : Q.Marked)
    (how : c=a ∧ s=h ∨ c=a+1 ∧ s=1) (w : Mutual (P.take p) (Q.take q) a) :
    P ≈ʳ Q :=
  Guard.equal (W:=portableRule) (z:=0)
    ⟨slot,mp,mq,slot.ge,a,_,_,a,id,id,how,w,Rebase.id _ w.out.ax,Rebase.id _ w.out.ay,
      fun _ _ => rfl⟩ portable_lifts portable_bound

end BM.Table
