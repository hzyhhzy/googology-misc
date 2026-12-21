import ParenStockTail
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {F G' : Nat → Nat}

/-- A stored copy of the long replacement. The active path can
cross any point after the new anchor up to the first tail column. -/
structure HeldTail (A Q : Table h) (u m i b : Nat) (F g : Nat → Nat) : Prop where
  emb : Emb A Q g
  front : Emb (A.take u) Q F
  earlier : g A.n<b
  old : ∀ x, x<u → g x=F x
  way : Chain Q m (g u) (F u)
  cross : ∃ a, F u<a ∧ a<b ∧ Chain Q 1 b a ∧ (i<A.n → a≤g (i+1))

namespace HeldTail
variable (w : HeldTail A Q u m i b F g)
include w

theorem lift (ua : u≤A.n) (e : Emb Q Y f) (le : b≤Q.n) :
    HeldTail A Y u m i (f b) (f ∘ F) (f ∘ g) := by
  refine ⟨w.emb.comp e,w.front.comp e,e.mono w.earlier le,fun x hx =>
    congrArg f (w.old x hx),e.path (w.emb.size ua) w.way,?_⟩
  obtain ⟨a,l,h,c,v⟩ := w.cross
  exact ⟨_,e.mono l (by omega),e.mono h le,e.path le c,fun y =>
    e.weak (v y) (w.emb.size y)⟩

theorem cap (ua : u≤A.n) (c : Crown Q b m (F u)) (h : 1<m) :
    HeldTail A (Q.capAt b m (F u)) u m i b F g := by
  have l := w.earlier
  have p : Pre (Q.take (b-1)) (Q.capAt b m (F u)) := by
    rw [←c.dropPre];exact take_pre _ _
  have h' : F u<b := c.lt
  have fr := w.front
  have r : (A.take u).n=u := Nat.min_eq_left ua
  refine ⟨(w.emb.cut (Q.take_pre _) (by rw [take_n];have := c.le;omega)).extend p,
    (fr.cut (Q.take_pre _) (by rw [r,take_n];have := c.le;omega)).extend p,l,w.old,?_,?_⟩
  · exact w.way.same fun x _ hx => c.prior (Nat.lt_of_le_of_lt
      (Nat.le_trans hx (w.emb.weak ua (Nat.le_refl _))) l) _
  obtain ⟨a,y,z,t,k⟩ := w.cross
  refine ⟨a,y,z,t.same ?_,k⟩
  intro x _ hx
  rcases Nat.eq_or_lt_of_le hx with e|l
  · subst x;exact c.beforeRow h
  exact c.prior l _

variable [R : Rank h]

theorem supply (l : u<i) (up : 0<u) (e : Detached A u m i)
    (v : Slot P A u m p i) (q : Pre X P) (len : p≤X.n)
    (ma : A.Marked) (live : Q.Live) (mq : Q.Marked)
    (high : 1<Q.top) (last : b=Q.n) (n : Nat) :
    ∃ V, Veneer X (Q.expand n) V p F ∧ V ≺ʳ Q := by
  subst b
  let L := A.stitch (A.take u) i
  have ml := e.relax.shorter ma
  have r := e.shorten
  have d := r.flip.detached
  have l0 := e.relax.delete
  have bk := l0.back
  have gu : g u≤Q.drop.n := by
    rw [drop_n];have := w.earlier
    have := w.emb.weak (Nat.le_trans e.base e.le) (Nat.le_refl _);omega
  have v0 : Emb L Q.drop (g ∘ move (u+1) (i-u)) :=
    bk.toEmb.comp (w.emb.cut (Q.take_pre _) (by rw [drop_n];have := w.earlier;omega))
  have el : (A.take u).n=u := Nat.min_eq_left (Nat.le_trans e.base e.le)
  have t : Emb (L.take u) Q.drop F := by
    unfold L
    rw [←l0.common]
    exact w.front.cut (Q.take_pre _) (by rw [el];exact Nat.le_trans w.way.le gu)
  obtain ⟨a,lt,h,c,y⟩ := w.cross
  have rk := live.stock mq high d up v0 t (by
    intro x hx;rw [Function.comp_apply,move_lt (by omega : x<u+1),w.old _ hx]) (by
      rw [Function.comp_apply,move_lt (Nat.lt_succ_self _)]
      exact w.way.cut (Q.take_pre _) gu)
    c lt (by rw [drop_n];omega) (by
      intro hx
      rw [Function.comp_apply,move_self,show u+1+(i-u)=i+1 by omega]
      exact y (by have := r.size;omega)) n
  have pre : Pre Q.drop (Q.expand n) := by
    rw [←expand_zero];exact Q.expand_pre (Nat.zero_le _)
  obtain ⟨V,hv,pr⟩ := (v.trans r).veneer (t.extend pre) ml (mq.expand _) q len
  exact ⟨V,hv,pr.desc.weak.thenBelow rk⟩

end HeldTail

end BM.Table
