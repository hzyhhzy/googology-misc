import ParenReframed
/-!
Rank of the long return is bounded by the short one, after
an arbitrary common change of background. Use the generator
as a reserve in a block body and as an offer at the head.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Reframed
variable (w : Reframed X Y G U V B a d k f)
include w

theorem topo : U.top=V.top := w.topU.trans (w.toClamp.top.trans w.topV.symm)

theorem cycle (lt : G.root<Y.n) : Cycle U V B d := by
  have low : V.root < B.root := by
    rw [←w.y.root_eq w.lty w.endY]
    exact Nat.lt_of_le_of_lt (w.y.old w.parent) w.lowB
  have small := w.y.len
  have av : 1<V.top := by rw [w.topV];exact w.active
  have s := w.lty
  have b : B.root < V.n := by rw [w.rootB];omega
  refine ⟨w.mu,w.mv,w.mb,w.liveB,by unfold Live;omega,b,Nat.le_of_lt w.ltVB,
    w.lenUV,fun _ hi => w.oldV hi,fun _ hi => w.priorU hi,w.topo,?_,
    .inr ⟨Nat.le_of_lt low,fun e => False.elim (Nat.ne_of_lt low e),?_⟩,.inr ?_⟩
  · intro r hr
    rw [w.terminalU (by rw [w.topo];exact hr : r<U.top),w.lenUV,
      w.liveB.pump_copy b (Nat.le_of_lt w.ltVB),w.terminalV hr]
  · rw [←w.x.root_eq w.ltx w.endX,←w.y.root_eq w.lty w.endY,w.root]
  have l := w.right
  refine ⟨Y.n-1+k,by rw [w.rootB];omega,⟨by omega,?_⟩,.inr av,
    Y,G,Y.n-1,f,w.y.through (by omega) (by omega),w.g.through (by omega) (by omega),
    ?_,w.my,?_⟩
  · rw [show Y.n-1+k+1=V.n by omega];exact .refl _
  · exact take_same _ (by omega) (by omega) (fun _ hi => w.prior (by omega))
  intro h' j hj
  exact w.descend.reach w.endY (by intro e;rw [e] at l;omega) hj

theorem head [R : Rank h] (eq : Y.n=G.root) : Head U V B d := by
  have len : V.n=B.root := by rw [w.y.len,w.rootB,eq]
  have old : (B.take B.root).n=B.root := Nat.min_eq_left (Nat.le_of_lt w.liveB.lt)
  have high : B.top<V.top := by rw [w.topB,w.topV];exact w.order eq
  have same : SameLow (B.take B.root) V B.top := by
    refine ⟨⟨old.trans len.symm,?_⟩,?_⟩
    · intro i hi r
      rw [old] at hi
      rw [B.take_p (Nat.le_of_lt hi),w.oldV (by omega : i<V.n)]
    intro r hr
    rw [old,B.take_p (Nat.le_refl _),w.terminalV (by omega : r<V.top),len]
  have supply : HeadSupply V B := by
    have l := w.live.lt
    have a0 := w.bound
    refine ⟨w.mv,w.mb,w.liveB,len,same,Y,G,G.n,f,w.my,?_,w.y.mask w.lty _,?_,?_⟩
    · rw [w.topB];exact w.offer eq
    · rw [eq,w.rootB];exact w.g.through (by omega) (by omega)
    rw [eq,w.rootB]
    exact (w.g.frontAt (by omega) (by omega)).mask (by rw [take_n];omega) _
  refine ⟨supply,w.mu,w.pos,by rw [w.lenUV,len],fun _ hi => w.priorU hi,?_,?_⟩
  · intro r hr;exact w.terminalU (by rw [w.topo];omega)
  intro r hr
  rw [w.topB] at hr
  have hi := w.live
  have hp := Nat.lt_of_lt_of_le hi hr
  rw [w.x.last_p w.ltx hp,w.y.last_p w.lty hp,w.len,eq,w.view.high hr]

theorem rank [R : Rank h] : U ≼ʳ V := by
  rcases Nat.eq_or_lt_of_le w.left with e|l
  · exact (w.head e.symm).rank
  exact (w.cycle l).rank

end Reframed
end BM.Table
