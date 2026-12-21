import ParenBud
/-!
The final repeat command is a minimal child of n. Only
comparisons whose right endpoint is n can gain a descendant.
If the word already has a descendant its last external t
cannot match the earlier word.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Pair.cut (p : Q.Pair r a b) (e : Pre P Q) (l : b≤P.n) : P.Pair r a b :=
  ⟨p.row,p.pos,p.lt,l,p.path.cut e l,by
    rw [e.eq (Nat.le_trans (Nat.le_of_lt p.lt) l),e.eq l,p.eq]⟩

theorem InOrder.append (g : P.InOrder r a b) (e : Pre P Q) (ab : a<b) (hb : b≤P.n)
    (last : ∀ u, 0<u → P.n<b+u → b+u≤Q.n → Q.Stream b u → Q.Match a b u →
      ∀ y, 0<y → Q.p (b+u) y≤move a (b-a) (Q.p (a+u) y)) : Q.InOrder r a b := by
  have ha := Nat.le_trans (Nat.le_of_lt ab) hb
  constructor
  · intro y hy prev
    rw [←e.eq ha,←e.eq hb]
    exact g.lead _ hy fun z hz hz' => by rw [e.eq hb,e.eq ha,prev _ hz hz']
  intro tie u hu ub st mt y hy er
  by_cases le : b+u≤P.n
  · have l : a+u≤P.n := by omega
    rw [←e.eq l,←e.eq le]
    apply g.next (fun z hz => by rw [e.eq hb,e.eq ha,tie _ hz]) _ hu le _ _ _ hy
    · intro z hz hz';rw [e.eq le,e.eq l,er _ hz hz']
    · intro v hv hv';rw [e.eq (by omega : b+v≤P.n)];exact st _ hv hv'
    intro v hv hv' z hz
    rw [e.eq (by omega : b+v≤P.n),e.eq (by omega : a+v≤P.n),mt _ hv hv' _ hz]
  exact last _ hu (by omega) ub st mt _ hy

structure Repeatable (P : Table h) (n t m : Nat) : Prop extends Fair P n t m where
  branch : Chain P 1 P.n n
  more : P.n+1+t < n+n
  endEdge : ∃ s, 0<s ∧ s≤h ∧ P.p P.n s=t

namespace Repeatable
theorem bud (w : Repeatable P n t m) : Bud P n 1 := by
  obtain ⟨s,sp,sh,_⟩ := w.endEdge
  exact ⟨w.ord,by have := w.before;omega,by omega,by omega,w.branch⟩

theorem band (w : Repeatable P n t m) : Band (P.bud n 1) n t m := by
  have e := P.bud_pre n 1
  have z := w.bud
  refine ⟨z.ordinary,w.pos,w.before,Nat.le_trans w.start e.le,w.more,?_,?_⟩
  · intro y hy hu;rw [bud_n] at hu
    by_cases l : y≤P.n
    · rw [←e.eq l];exact w.first hy l
    rw [show y=P.n+1 by omega,z.hit (by omega) (by omega)]
    exact Nat.le_of_lt w.before
  intro y r hy hu hr sm;rw [bud_n] at hu
  by_cases l : y≤P.n
  · rw [←e.eq l] at sm ⊢;exact w.outer hy l hr sm
  rw [show y=P.n+1 by omega,bud_at w.start z.hh hr] at sm ⊢
  split at sm
  · omega
  rw [if_neg (by omega)]
  exact .zero _ _ _

theorem last (w : Repeatable P n t m) (ok : Inspect n t m r a b) (nb : n≤b)
    (p : P.Pair r a b) (hu : 0<u) (lt : P.n<b+u) (ub : b+u≤(P.bud n 1).n)
    (st : (P.bud n 1).Stream b u) (mt : (P.bud n 1).Match a b u)
    (hy : 0<y) : (P.bud n 1).p (b+u) y≤move a (b-a) ((P.bud n 1).p (a+u) y) := by
  rw [bud_n] at ub
  have eq : b+u=P.n+1 := by omega
  rw [eq]
  have z := w.bud
  by_cases h : y=1
  · subst y;rw [z.hit (by omega) (by omega)]
    have l := st _ hu (Nat.le_refl _)
    rw [eq,z.hit (by omega) (by omega)] at l
    have e : b=n := by omega
    subst b
    have ab := p.lt
    have hr : 0<r ∧ a≤t := by unfold Inspect at ok;omega
    have pe := P.bud_pre n 1
    rcases Nat.eq_or_lt_of_le w.start with e|l
    · have h : u=1 := by omega
      subst u
      have c := w.mp.mono p.le p.path hr.1
      have f := w.ord.inside p.le c (by omega : a<a+1) (by omega)
      rw [←pe.eq (by omega : a+1≤P.n),move_ge f];omega
    obtain ⟨s,hs,_,edge⟩ := w.endEdge
    have f := mt (P.n-n) (by omega) (by omega) s hs
    rw [show n+(P.n-n)=P.n by omega,←pe.eq (Nat.le_refl _),edge] at f
    have := w.before
    unfold move at f;split at f <;> omega
  rw [z.clear (by omega : 1<y)];omega

theorem fair (w : Repeatable P n t m) : Fair (P.bud n 1) n t m := by
  have e := P.bud_pre n 1
  refine ⟨w.band,?_,?_⟩
  · have g := w.frozen
    rw [←e.take_eq,take_take,Nat.min_eq_right (by have := w.start;omega)] at g
    exact g
  intro r a b nb ok p
  by_cases l : b≤P.n
  · have old := p.cut e l
    exact (w.order nb ok old).append e p.lt l fun _ h l u s v _ y => w.last ok nb old h l u s v y
  have h := p.le
  rw [bud_n] at h
  have eq : b=P.n+1 := by omega
  subst b
  constructor
  · intro y hy _
    rcases Nat.eq_or_lt_of_le (show r+1≤y by omega) with f|f
    · subst y;rw [p.eq];omega
    rw [w.bud.clear (by omega : 1<y)];omega
  intro _ u hu ub;rw [bud_n] at ub;omega

end Repeatable
end BM.Table
