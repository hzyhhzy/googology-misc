import ParenArenaBack
/-!
One genuine turn moves the comparison to the last
station. Induction on the number of intervening turns,
followed by the supremum rule, proves the upper bound.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Crown.width (c : Crown Q b m a) : (Q.capAt b m a).w=b-a := by
  rw [Table.w,c.n,c.root]

theorem Crown.turnEq (c : Crown Q b m a) (s : Stand Q Q Y a b m)
    (d : Crown Y (b+(b-a)) m b) :
    (Q.capAt b m a).turn=Y.capAt (b+(b-a)) m b := by
  have l := c.lt
  have n : (Q.capAt b m a).turn.n=b+(b-a) := by rw [turn_n,c.n,c.width]
  have b0 : ∀ i, a<i → i≤b → ∀ r, (Q.capAt b m a).turn.p (i+(b-a)) r =
      move a (b-a) ((Q.capAt b m a).p i r) := by
    intro i hi h r
    have v := c.live.turn_copy (by rw [c.root];exact hi : (Q.capAt b m a).root<i)
      (by rw [c.n];exact h) r
    rw [c.width,c.root] at v;exact v
  refine Table.ext (n.trans d.n.symm) ?_
  intro x _ hx r _ _
  rw [n] at hx
  rcases Nat.eq_or_lt_of_le hx with eq|lt
  · subst x;rw [b0 b l (Nat.le_refl _)]
    rcases Nat.lt_trichotomy r m with g|g|g
    · rw [d.beforeRow g,c.beforeRow g,s.slide.copy l c.le]
    · rw [g,c.hit,d.hit,move_self,Nat.add_sub_of_le s.le]
    rw [d.above g,c.above g,move_lt c.pos]
  rw [d.prior lt]
  rcases Nat.lt_trichotomy x b with e|e|e
  · rw [turn_old (by rw [c.n];exact e : x<(Q.capAt b m a).n),c.prior e,s.atPoint (.inl e)]
  · subst x
    have v := c.live.turn_seam r
    rw [seam,c.top,c.root,c.n,c.prior l] at v
    rw [v];split
    · rename_i g;rw [c.beforeRow g,s.atPoint (.inr ⟨rfl,g⟩)]
    rw [s.high (by omega : m≤r)]
  have ix : a<x-(b-a) := by omega
  have ib : x-(b-a)<b := by omega
  rw [show x=x-(b-a)+(b-a) by omega,b0 _ ix (Nat.le_of_lt ib),c.prior ib,
    s.slide.copy ix (Nat.le_trans (Nat.le_of_lt ib) c.le)]

theorem Crown.dropPre (c : Crown Q b m a) : (Q.capAt b m a).drop=Q.take (b-1) := by
  unfold drop;rw [c.n]
  have l := c.lt
  apply take_same _ (by rw [c.n];omega) (Nat.le_trans (Nat.sub_le _ _) c.le)
  intro x hx;exact c.prior (by omega)

variable [R : Rank h]

theorem Arena.terms (w : Arena P Q X U m t u k f)
    (poll : Poll P m t u j X) (pt : P.Station m u j) (uj : u<j) (n : Nat) :
    (Q.capAt (j+k) m (f u)).expand n ≺ʳ U := by
  induction n generalizing k f Q U with
  | zero =>
    have c := w.crown pt uj
    rw [expand_zero,c.dropPre]
    have p := pt.2.1.le
    have h := w.trunk.start
    have v := w.length
    have pre : Pre (Q.take (j+k-1)) U := .by_take (same_pre w.bg (by omega))
    apply pre.desc.strict
    intro e
    have a := congrArg Table.n e
    rw [take_n] at a;omega
  | succ n ih =>
    have c := w.crown pt uj
    obtain ⟨V,v⟩ := w.stand pt
    have j0 := w.chart.shift (w.gap pt uj)
    rw [j0] at v
    obtain ⟨Y,y⟩ := Stand.build c w.mq (Nat.le_trans (Nat.le_of_lt c.lt) c.le) rfl
    have g := w.shift v y
    have z := ih g
    have d := g.crown pt uj
    have q : (move (f u) (j+k-f u) ∘ f) u=j+k := by
      rw [Function.comp_apply,move_self,Nat.add_sub_of_le v.le]
    rw [←Nat.add_assoc,q] at z d
    have z' := w.back poll (Lex.irrefl _) (by rw [j0];exact v) z
    rw [←c.turnEq y d] at z'
    rw [Nat.add_comm n 1,←c.live.expand_add 1 n]
    exact z'

theorem Arena.upper (w : Arena P Q X U m t u k f)
    (poll : Poll P m t u j X) (pt : P.Station m u j) (uj : u<j) :
    Q.capAt (j+k) m (f u) ≼ʳ U :=
  .of_terms fun n _ => w.terms poll pt uj n

end BM.Table
