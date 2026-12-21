import ParenGrove
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Grove
variable (w : Grove P Q x b m u q l)
include w

theorem against (pos : 0<u) (n : q≤Q.n) (ib : i<b) (g : Incident Q i s d t)
    (bt : b<t) (tq : t≤q) : False := by
  have z : t=q := by
    by_cases h : t<q
    · have e := w.line (by omega : b+1<t+1) h
      have r := g.right.edge (by omega : t<t+1) (by omega)
        (Nat.le_of_lt_succ (Q.lt (by omega : 0<t+1) 1))
      omega
    omega
  subst t
  have c := g.back
  have e := g.low
  rcases w.last with ⟨_,ctrl,f⟩|⟨_,ctrl,f⟩
  · rw [ctrl,f] at c
    have h : Wall Q i b := by
      refine ⟨by omega,by omega,?_⟩
      intro y by0 n0 a
      rcases Nat.lt_or_ge q y with l|l
      · exact g.right.edge l n0 (by omega)
      rcases w.external by0 l (by omega : 0<1) a pos with k|k <;> omega
    obtain ⟨y,r,b0,yq,k,h0⟩ := g.witness h bt
    rcases w.external b0 (Nat.le_of_lt yq) (by omega : 0<r) (by omega) pos with h|h <;> omega
  rw [ctrl,f] at c;omega

theorem extra (pos : 0<u) (n : q≤Q.n) : ExtraPart P Q x b m u q :=
  ⟨fun _ _ h l r k => w.external h l r k pos,fun _ _ a _ d l => w.calm pos a d l,
    fun _ _ _ _ _ h v bt e => False.elim (w.against pos n h v bt e)⟩

theorem quiet (fence : Wall Q b q) (l0 : l<y) (yn : y≤Q.n) (hr : 0<r)
    (a : Q.p y r≤q) (high : 1<r ∨ b+1<Q.p y r) (mq : Q.Marked) : Q.p y r≤b := by
  rcases Nat.lt_or_ge q y with h|h
  · exact fence.limit mq h yn hr a
  rcases w.last with e|⟨e,t,g⟩
  · omega
  by_cases k : r=1
  · rw [show y=q by omega,k,g] at high;omega
  rw [show y=q by omega,Q.above_control (by omega : Q.control q<r)];exact Nat.zero_le _

theorem bed (mq : Q.Marked) (fence : Wall Q b q) : Bed Q (b+1) l := by
  have g := w.bound
  refine ⟨w.block,⟨w.block.base,w.block.le,?_⟩,.free ?_⟩
  · intro y l0 yn hl
    exact Nat.le_of_not_gt fun e => by
      have := w.quiet fence l0 yn (by omega : 0<1) (by omega) (.inr e) mq
      omega
  intro y r l0 yn hr eq
  have := w.quiet fence l0 yn (by omega : 0<r) (by omega) (.inl hr) mq
  omega

theorem bud (mq : Q.Marked) (fence : Wall Q b q) (e : l<q) : Auxiliary Q q := by
  have := w.bound
  refine ⟨by rcases w.last with a|a <;> omega,?_⟩
  intro y r h yn hr eq
  have := fence.limit mq h yn hr (Nat.le_of_eq eq);omega

end Grove

end BM.Table
