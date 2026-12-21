import ParenUpperLeg
/-!
Read a shifted table at a specified station. Its anchor
receives the low rows of the station and keeps the high
rows of the original occurrence.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {c e : Nat} {f g : Nat → Nat}

structure Stand (Q U V : Table h) (a b m : Nat) : Prop where
  le : a≤b
  slide : Slide U V a (b-a) m
  mv : V.Marked
  atPoint : ∀ ⦃x r⦄, x<b ∨ x=b ∧ r<m → V.p x r=Q.p x r

namespace Stand
theorem pos (w : Stand Q U V a b m) : 0<a := w.slide.pos
theorem n (w : Stand Q U V a b m) : V.n=U.n+(b-a) := w.slide.len
theorem bn (w : Stand Q U V a b m) : b≤V.n := by
  have := w.n;have := w.slide.le;omega
theorem high (w : Stand Q U V a b m) (hr : m≤r) : V.p b r=U.p a r := by
  have y := w.slide.high hr;rw [Nat.add_sub_of_le w.le] at y;exact y
theorem low (w : Stand Q U V a b m) (hr : r<m) : Chain V r b a := by
  have y := w.slide.low hr;rw [Nat.add_sub_of_le w.le] at y;exact y

theorem build (c : Crown Q b m a) (mu : U.Marked) (a0 : a≤U.n)
    (eq : Q.take a=U.take a) : ∃ V, Stand Q U V a b m := by
  have l := c.lt
  have sh : Slide (U.take a) (Q.inheritAt b m a) a (b-a) m := by
    refine Slide.from_head a0 c.pos (by rw [c.size];omega) ?_ ?_ ?_
    · intro x r hx;rw [c.old (by omega : x<b),common_initial eq (by omega : x≤a)]
    · intro r hr;rw [Nat.add_sub_of_le (by omega : a≤b),c.high hr,common_initial eq (Nat.le_refl a)]
    intro r hr;rw [Nat.add_sub_of_le (by omega : a≤b)]
    apply (c.mp.mono c.le c.path (by omega : r≤m-1)).same
    intro i _ hi
    rcases Nat.eq_or_lt_of_le hi with e|e
    · subst i;exact c.under hr
    exact c.old e _
  have pre := (Q.inheritAt b m a).join_pre U a (move a (b-a))
  have l' := sh.append a0
  refine ⟨_,by omega,l',l'.headAt mu (by
    rw [show a+(b-a)=(Q.inheritAt b m a).n by rw [c.size];omega,pre.take_eq]
    exact c.tipMark),?_⟩
  intro x r hx
  rw [←pre.eq (by rw [c.size];omega : x≤(Q.inheritAt b m a).n)]
  rcases hx with h|⟨rfl,h⟩
  · exact c.old h _
  exact c.under h

theorem same (w : Stand Q U V a b m) (x : Stand Q X Y a b m)
    (bg : U.take c=X.take c) (ac : a≤c) (cu : c≤U.n) (cx : c≤X.n) :
    V.take (c+(b-a))=Y.take (c+(b-a)) := by
  have p := w.le
  apply take_same _ (by rw [w.n];omega) (by rw [x.n];omega)
  intro i hi r
  by_cases l : i≤b
  · by_cases g : i<b ∨ i=b ∧ r<m
    · rw [w.atPoint g,x.atPoint g]
    rw [show i=b by omega,w.high (by omega : m≤r),x.high (by omega : m≤r),common_initial bg ac]
  have eq : i=i-(b-a)+(b-a) := by omega
  rw [eq,w.slide.copy (by omega : a<i-(b-a)) (by omega),
    x.slide.copy (by omega : a<i-(b-a)) (by omega),common_initial bg (by omega : i-(b-a)≤c)]

theorem expand (w : Stand Q U V a b m) (l : U.Live) (ar : a≤U.root)
    (high : a=U.root → m≤U.top) (k : Nat) :
    Stand Q (U.expand k) (V.expand k) a b m := by
  refine ⟨w.le,w.slide.expand l ar high k,w.mv.expand k,?_⟩
  intro i r h
  have := l.lt;have := w.n
  rw [expand_old (by omega : i<V.n),w.atPoint h]

end Stand

theorem Chart.moved (w : Chart X U c k f) (s : Slide U V a d m) (ac : a≤c+k) :
    Chart X V c (k+d) (move a d ∘ f) := by
  refine ⟨by rw [←Nat.add_assoc];exact w.toRebase.slide s ac,?_⟩
  intro i hi;rw [Function.comp_apply,w.shift hi,move_ge (by omega : a≤i+k),Nat.add_assoc]

end BM.Table
