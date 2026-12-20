import BMHatTurn
/-! Closed block fronts. The original offer refers to the unmodified
matrices and is kept separately from the current prefix. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure HeadSupply (P G : Table h) : Prop where
  mp : P.Marked
  mg : G.Marked
  live : G.Live
  len : P.n = G.root
  same : SameLow (G.take G.root) P G.top
  data : ∃ Y Z k f, Y.Marked ∧ Offer Y Z G.top k ∧ Mask Y P G.top f ∧
    Rebase Z G Y.n G.root f ∧ Mask (Z.take Y.n) (G.take G.root) G.top f

theorem HeadSupply.high (w : HeadSupply P G) : G.top < P.top := by
  obtain ⟨_,_,_,_,_,o,m,_⟩ := w.data
  rw [m.top o.high];exact o.high

theorem HeadSupply.pos (w : HeadSupply P G) : P.Live := Nat.lt_trans w.live w.high

theorem HeadSupply.prefix (w : HeadSupply P G) : (G.take G.root).n = G.root :=
  Nat.min_eq_left (Nat.le_of_lt w.live.lt)

theorem HeadSupply.low (w : HeadSupply P G) (hr : r ≤ G.top) : G.p G.root r = P.p P.n r := by
  have h := w.same.low hr
  rwa [w.prefix,G.take_p (Nat.le_refl _)] at h

structure Head (X P G : Table h) (d : Nat) : Prop extends HeadSupply P G where
  mx : X.Marked
  nonzero : 0 < d
  endX : X.n = G.root+d*G.w
  orig : ∀ ⦃i⦄, i < X.n → ∀ r, X.p i r = (G.pump d).p i r
  terminal : ∀ ⦃r⦄, r < G.top → X.p X.n r = (G.pump d).p X.n r
  upper : ∀ ⦃r⦄, G.top ≤ r → X.p X.n r = P.p P.n r

theorem Stage.head [R : Rank h] (w : Stage X C G d) (e : C.n = G.root+d*G.w) :
    Head X (X.quotient G d) G d := by
  let P := X.quotient G d
  have len : P.n = G.root := by unfold P;rw [w.front e,raise_n]
  have init : (G.take G.root).n = G.root := Nat.min_eq_left (Nat.le_of_lt w.live.lt)
  have same : SameLow (G.take G.root) P G.top := by
    refine ⟨⟨init.trans len.symm,?_⟩,?_⟩
    · intro i hi r
      rw [init] at hi
      unfold P
      rw [G.take_p (Nat.le_of_lt hi),w.front e,X.raise_past hi,w.prior (Nat.lt_trans hi w.live.lt)]
    intro r hr
    rw [len,init,G.take_p (Nat.le_refl _)]
    unfold P
    rw [w.front e,X.raise_low _ hr,w.prior w.live.lt]
  have a : HeadSupply P G := by
    refine ⟨w.proper.marked,w.std.marked,w.live,len,same,P,G,G.n,id,w.proper.marked,
      w.offer e (Nat.le_refl _),.id _ _,?_,?_⟩
    · rw [len];exact Rebase.id _ (Nat.le_of_lt w.live.lt)
    rw [len];exact .id _ _
  refine ⟨a,w.input.marked,w.pos,w.n.trans e,fun _ hi => w.prev hi,?_,?_⟩
  · intro r hr
    rw [(w.through e).2 _ (Nat.le_of_lt hr),w.column e,w.n,e]
  intro r hr
  rw [w.front e,raise_n,(w.head_ready e).high hr]

namespace Head

theorem left (w : Head X P G d) : G.root < X.n := by
  rw [w.endX];have := Nat.mul_pos w.nonzero w.live.wpos;omega

theorem common (w : Head X P G d) : X.take G.root = G.take G.root := by
  apply take_same _ (Nat.le_of_lt w.left) (Nat.le_of_lt w.live.lt)
  intro i hi r
  rw [w.orig (Nat.lt_of_le_of_lt hi w.left),pump_old (Nat.lt_of_le_of_lt hi w.live.lt)]

theorem old (w : Head X P G d) (hi : i ≤ P.n) (hr : i = P.n → r ≤ G.top) :
    X.p i r = P.p i r := by
  have hl := w.len
  rw [common_initial w.common (by omega : i ≤ G.root)]
  rcases Nat.eq_or_lt_of_le hi with he|lt
  · subst i;rw [←w.low (hr rfl),hl]
  have h : i < (G.take G.root).n := by rw [w.prefix];omega
  rw [←G.take_p (by omega : i ≤ G.root)]
  exact w.same.past h _

theorem front (w : Head X P G d) : Slide P X G.root (d*G.w) G.top := by
  have len := w.len
  refine ⟨w.live.pos,by omega,by rw [len,w.endX],?_,?_,?_,?_⟩
  · intro i r t;exact w.old (by omega) (by omega)
  · intro r hr;rw [←w.endX,w.upper hr,len]
  · intro r hr
    exact (w.live.pump_ret w.mg hr d).same (fun i _ hi => by
      rcases Nat.eq_or_lt_of_le hi with he|lt
      · rw [he,←w.endX,w.terminal hr]
      exact w.orig (by rw [w.endX];exact lt) _)
  intro i hi hi';omega

theorem mask (w : Head X P G d) : Mask P X G.top (move G.root (d*G.w)) := by
  have len := w.len
  refine ⟨w.front.emb,by rw [len,move_self,←w.endX],?_⟩
  intro r hr
  rw [w.upper (Nat.le_of_lt hr),move_lt (by rw [←len];exact P.lt w.pos.npos _ : P.p P.n r < G.root)]

theorem top (w : Head X P G d) : X.top = P.top := w.mask.top w.high

theorem root (w : Head X P G d) : X.root = P.root := by
  rw [←w.mask.root w.high,move_lt (by rw [←w.len];exact w.pos.lt : P.root < G.root)]

theorem active (w : Head X P G d) : X.Live := w.mask.live w.pos w.mask.last

end Head
end BM.Table
