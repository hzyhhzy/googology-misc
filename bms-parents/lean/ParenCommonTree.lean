import ParenPiece
/-!
Graft a pruned return or a truncated forest at the common
position P.n with virtual anchor t.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def cutRow (h m s : Nat) := if s=m then h+1 else s
def limb (P : Table h) (m t d z s : Nat) :=
  P.graft d z (P.n-d) t (cutRow h m s)
def branchTip (P : Table h) (m t d z s : Nat) :=
  let Q := P.limb m t d z s
  if s=m then Q.capAt Q.n m t else Q
def raw (P : Table h) (m t d z s : Nat) :=
  let Q := P.branchTip m t d z s
  if s=m then Q else Q.bud P.n 1
def reduced (P : Table h) (m t d z s : Nat) :=
  let Q := P.limb m t d z s
  if s=m then Q.capAt (Q.compact P.n t m) m t else Q.bud P.n 1

@[simp] theorem limb_n (P : Table h) (m t d z s : Nat) :
    (P.limb m t d z s).n=z+(P.n-d) := rfl

variable [R : Rank h]
namespace Piece

theorem commonTree (w : Piece P m t u i j d y z s) :
    Graft P i d z (P.n-d) t m (cutRow h m s) := by
  have id' := w.arm.gt
  have ti := Nat.le_trans w.tu w.ui
  have hi := w.high
  have hh := w.height
  have l := w.dn
  have h := w.tall
  have n := w.zn
  have g := w.dz
  refine ⟨w.good,w.pos,ti,id',g,n,by omega,by omega,hi,by unfold cutRow;split <;> omega,
    ?_,w.fromT w.src,?_,w.arm.edge,fun _ dx xz => w.tree dx (Nat.le_trans xz n),?_,?_⟩
  · apply w.ord.forest (Nat.le_refl _) (w.mp.mono (Nat.le_refl _) w.toT (by omega : 1≤m-1))
      (by omega) (by omega)
  · rcases Nat.eq_or_lt_of_le w.ui with e|e
    · rw [←e];exact .inl w.link
    exact .inr (w.same w.src e)
  · intro x r dx xz hr lo eq
    by_cases a : x<j
    · exact w.ceiling dx a hr eq
    have p := w.zj
    have q : x=j := by omega
    subst x;apply Nat.le_of_not_gt;intro f
    have := w.mp.row_le w.jn (Nat.le_of_lt f)
    have := w.dst.2.2;have := w.ui;omega
  intro x r dx xz hr lo
  by_cases e : x=z → r<s
  · exact .inl (w.clean dx xz hr e)
  have f : x=z := by omega
  subst x
  rcases Nat.eq_or_lt_of_le w.sm with eq|gt
  · have k := (w.rise eq).1
    subst z;exact .inl (.inl (w.upperEnd (by omega)))
  have a := (w.power gt).2.1
  rw [cutRow,if_neg (by omega : s≠m)] at lo ⊢
  have q : r=s := by omega
  subst r
  exact .inr ⟨rfl,rfl,w.sm,Nat.le_trans w.tu a.out,a.small,a.through.1⟩

theorem limbFair (w : Piece P m t u i j d y z s) :
    Fair (P.limb m t d z s) P.n t m := by
  have f := w.commonTree.fair
  rw [Nat.add_sub_of_le w.dn] at f
  exact f

theorem commonBloom (w : Piece P m t u i j d y z s) (eq : s=m) :
    Bloom (P.limb m t d z s) P.n t m (P.limb m t d z s).n := by
  have a := (w.rise eq).1
  subst z
  have g := w.commonTree.bloom w.height (by rw [cutRow,if_pos eq];omega) w.nearEnd w.sameEnd
  rw [Nat.add_sub_of_le w.dn] at g
  exact g

theorem stemAt (w : Piece P m t u i j d y z s) :
    (P.limb m t d z s).p P.n 1=t := by
  have f := w.commonTree.start
  rw [Nat.add_sub_of_le w.dn] at f;exact f

theorem limbChild (w : Piece P m t u i j d y z s) (nx : P.n<x)
    (hi : x≤(P.limb m t d z s).n) : P.n≤(P.limb m t d z s).p x 1 := by
  rw [limb_n] at hi
  have dn := w.dn
  obtain ⟨v,lt,le,eq⟩ : ∃ v, d<v ∧ v≤z ∧ x=v+(P.n-d) :=
    ⟨x-(P.n-d),by omega,by omega,by omega⟩
  have g := w.commonTree
  have e := w.tree lt (Nat.le_trans le w.zn)
  rw [eq,limb,g.cell (by omega) le (by omega) (by have := g.cut;omega),squash_hi _ _ e]
  omega

theorem commonPower (w : Piece P m t u i j d y z s) (lt : s<m) :
    Repeatable (P.limb m t d z s) P.n t m := by
  have a := (w.power lt).2.1
  have h := w.commonTree
  refine ⟨w.limbFair,?_,?_,s,a.rowPos,a.sh,?_⟩
  · generalize f : (P.limb m t d z s).n=x
    have xge := w.limbFair.start
    suffices ∀ y, P.n≤y → y≤(P.limb m t d z s).n → Chain (P.limb m t d z s) 1 y P.n by
      rw [←f];exact this _ xge (Nat.le_refl _)
    intro y
    induction y using Nat.strongRecOn with
    | ind y ih =>
      intro ny ly
      rcases Nat.eq_or_lt_of_le ny with g|g
      · subst y;exact .refl _
      exact .step (ih _ (Table.lt _ (by omega) _) (w.limbChild g ly)
        (Nat.le_trans (Table.le _ _ _) ly))
  · rw [limb_n];have := a.ej;have := w.jn;have := h.td;have := a.de;omega
  rw [limb_n,limb,h.cell w.dz (Nat.le_refl _) a.rowPos
    (by rw [cutRow,if_neg (by omega : s≠m)];omega),
    squash_mid (Nat.le_trans w.tu a.out) (Nat.lt_trans a.small w.arm.gt)]

end Piece
end BM.Table
