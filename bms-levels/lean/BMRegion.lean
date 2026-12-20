import BMForest
/-!
A block of completed children of an anchor cannot be addressed by
its continuation. Locate the last child containing a high incoming
edge, via finite searches.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

structure Region (P : Table h) (a l : Nat) : Prop where
  base : a ≤ l
  le : l ≤ P.n
  path : Chain P 1 l a
  stop : ∀ ⦃x y⦄, l < x → x ≤ P.n → a < y → y ≤ l → ¬Chain P 1 x y

namespace Region

theorem self (ha : a ≤ P.n) : Region P a a :=
  ⟨Nat.le_refl _,ha,.refl _,fun _ _ _ _ _ _ => by omega⟩

theorem prior (w : Region P a l) (o : P.Ordinary) (hy : a ≤ y) (he : y ≤ l) :
    Chain P 1 y a := o.forest w.le w.path hy he

theorem ends (w : Region P a l) (hy : a < y) (he : y ≤ l) : P.treeEnd y ≤ l := by
  have := w.le
  by_cases h1 : l < P.treeEnd y
  · exact False.elim (w.stop h1 (P.treeEnd_le _) hy he (treeEnd_path (by omega)))
  omega

theorem edge (w : Region P a l) (mp : P.Marked)
    (hx : l < x) (hx' : x ≤ P.n) (hr : 0 < r) (hy : P.p x r ≤ l) : P.p x r ≤ a := by
  by_cases ha : a < P.p x r
  · exact False.elim (w.stop hx hx' ha hy (mp.first hx' hr))
  omega

end Region

theorem Branch.region (d : Branch P a x b) (o : P.Ordinary) (hx : x ≤ P.n) :
    Region P a (P.treeEnd b) := by
  have h := d.path.le
  have l := (d.path.end_le hx)
  have p := d.gt
  have e := P.treeEnd_le b
  have c := treeEnd_path (show b ≤ P.n by omega)
  have w : Branch P a (P.treeEnd b) b := ⟨p,d.edge,c⟩
  refine ⟨by omega,e,w.ancestor,?_⟩
  intro z y hz hz' hy hy' path
  have sub := o.forest hz' path hy' (Nat.le_of_lt hz)
  have r := w.low sub hy
  have j := (path.trans (c.squeeze sub r)).end_le hz'
  omega

def lastRef (P : Table h) (a r : Nat) := lastHit (fun i => P.p i r == a) P.n

def incoming (P : Table h) (a : Nat) := lastHit (fun r => 0 < P.lastRef a r) h

theorem incoming_le (P : Table h) (a : Nat) : P.incoming a ≤ h := lastHit.le _ _

theorem lastRef_le (P : Table h) (a r : Nat) : P.lastRef a r ≤ P.n := lastHit.le _ _

theorem lastRef_hi (ha : 0 < a) (hr : 0 < r) (e : P.p x r = a) :
    x ≤ P.lastRef a r := by
  have hp := P.bound hr (show P.p x r ≠ 0 by omega)
  exact lastHit.maximal (by omega) hp.1 (beq_iff_eq.mpr e)

theorem incoming_hi (ha : 0 < a) (hr : 0 < r) (e : P.p x r = a) :
    r ≤ P.incoming a := by
  have hp := P.bound hr (show P.p x r ≠ 0 by omega)
  have := lastRef_hi ha hr e
  exact lastHit.maximal hr hp.2.1 (decide_eq_true (by omega : 0 < P.lastRef a r))

theorem lastRef_hit (hc : 0 < P.lastRef a r) : P.p (P.lastRef a r) r = a :=
  beq_iff_eq.mp (lastHit.hit hc)

theorem incoming_hit (hc : 0 < P.incoming a) : 0 < P.lastRef a (P.incoming a) :=
  of_decide_eq_true (lastHit.hit hc)

theorem incoming_pos (hc : 0 < P.incoming a) : a < P.n := by
  have hp := P.lt (incoming_hit hc) (P.incoming a)
  rw [lastRef_hit (incoming_hit hc)] at hp
  exact Nat.lt_of_lt_of_le hp (P.lastRef_le _ _)

theorem Chain.direct (c : Chain P r x a) (hx : a < x) :
    ∃ y, Chain P r x y ∧ a < y ∧ P.p y r = a := by
  obtain ⟨y,d,h1,h2,h3⟩ := c.crossed (Nat.lt_succ_self _) hx
  exact ⟨y,d,h1,by have := h3.le;omega⟩

theorem incoming_of_edge (ha : 0 < a) (e : 0 < P.incoming a) :
    ∃ x, a < x ∧ x ≤ P.n ∧ P.p x (P.incoming a) = a := by
  have eq := lastRef_hit (incoming_hit e)
  have d := P.bound e (show P.p (P.lastRef a (P.incoming a)) (P.incoming a) ≠ 0 by omega)
  exact ⟨_,by omega,d.1,eq⟩

def splitEnd (P : Table h) (a t : Nat) :=
  P.treeEnd (P.child a (P.lastRef a (t+1)))

structure Divider (P : Table h) (a t l : Nat) : Prop extends Region P a l where
  ord : P.Ordinary
  pos : 0 < a
  row : 0 < t
  highest : t+1 ≤ P.incoming a
  data : ∃ d b, Witness (P.take l) a t d b
  late : ∀ ⦃x r⦄, l < x → t < r → P.p x r ≠ a

namespace Divider

theorem find (o : P.Ordinary) (h1 : 0 < a) (ht : 0 < t) (e : t+1 ≤ P.incoming a) :
    Divider P a t (P.splitEnd a t) := by
  let b := P.lastRef a (t+1)
  let d := P.child a b
  let l := P.treeEnd d
  have hb : 0 < b := by
    obtain ⟨x,hx,hx',eq⟩ := incoming_of_edge h1 (show 0 < P.incoming a by omega)
    have c := o.marked.mono hx' (.one _ _ _) e
    rw [eq] at c
    obtain ⟨y,_,hy,hy'⟩ := c.direct hx
    exact Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_lt_of_le hy (lastRef_hi h1 (by omega) hy'))
  have hit : P.p b (t+1) = a := lastRef_hit hb
  have lt := P.lt hb (t+1)
  have len : b ≤ P.n := P.lastRef_le _ _
  have q := o.marked.first len (Nat.succ_pos t)
  rw [hit] at q
  have ch : Branch P a b d := q.branch (by omega)
  have reg : Region P a l := ch.region o len
  have e1 := reg.le
  have e2 := ch.gt
  have e3 := ch.path.le
  have e4 : b ≤ l := ch.path.end_le len
  have hl : (P.take l).n = l := by rw [take_n];omega
  refine ⟨reg,o,h1,ht,e,⟨d-1,b,?_⟩,?_⟩
  · change Witness (P.take l) _ _ _ _
    refine ⟨h1,ht,by omega,by omega,by omega,?_,⟨by omega,?_⟩,?_,o.marked.take _⟩
    · rw [P.take_p e4];exact hit
    · rw [hl,show d-1+1=d by omega]
      exact (treeEnd_path (by omega)).cut (P.take_pre _) (by rw [hl];exact Nat.le_refl _)
    rw [hl]
    exact reg.path.cut (P.take_pre _) (by omega)
  intro x r hx hr eq
  change l < x at hx
  have hx' := (P.bound (by omega : 0 < r) (show P.p x r ≠ 0 by omega)).1
  have c := o.marked.mono hx' (.one _ _ _) hr
  rw [eq] at c
  obtain ⟨y,d,hy,hy'⟩ := c.direct (by omega)
  have hh : y ≤ b := lastRef_hi h1 (by omega) hy'
  exact reg.stop hx hx' hy (by omega) (o.marked.mono hx' d (by omega))

theorem lt (w : Divider P a t l) : a < l := by
  obtain ⟨_,_,d⟩ := w.data
  have := d.lt
  rw [take_n] at this;omega

theorem hh (w : Divider P a t l) : t+1 ≤ h := Nat.le_trans w.highest (P.incoming_le a)

end Divider
end BM.Table
