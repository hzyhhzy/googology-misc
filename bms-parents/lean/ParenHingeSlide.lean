import ParenReplayTrail
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Hinge.translated (e : Hinge Z V b m p q)
    (s : Slide X V a d m) (hm : 0<m) (ab : a≤b) (late : q<a+d)
    (back : Chain Z m (Z.p b m) (V.p b m)) :
    Slide X Z a (p+(a+d-q)-a) m := by
  have l := e.left
  have h := e.right
  have n := s.len
  have z := e.size
  have eq : a+(p+(a+d-q)-a)=p+(a+d-q) := by omega
  have a0 := s.pos
  refine ⟨a0,s.le,by omega,?_,?_,?_,?_⟩
  · intro x r hx
    rw [e.fixed (by unfold Safe;omega : Safe b (m-1) r x),s.old hx]
  · intro r hr
    have c := e.tail (by omega : 0<a+d-q) (by have := s.le;omega) r
      (Nat.lt_of_lt_of_le hm hr)
    rw [Nat.add_sub_of_le (by omega : q≤a+d),s.high hr] at c
    rw [eq];exact (c.symm.same (Nat.le_trans (X.le _ _) (by omega))).1.symm
  · intro r hr
    rw [eq]
    have u : Link b m p q r (p+(a+d-q)) (a+d) :=
      .inr ⟨_,by omega,rfl,by omega⟩
    by_cases r0 : r=0
    · rw [r0];exact .base _ (by omega)
    exact e.linked (by have := s.le;omega) (by omega) back u
      (.fixed (.of_le ab (by omega))) (s.low hr)
  intro x hx hu r
  by_cases h0 : r=0
  · rw [h0,Z.base,X.base,move_ge (by omega : a≤x-1)];omega
  have c := e.tail (by omega : 0<x+d-q) (by omega) r (by omega)
  rw [Nat.add_sub_of_le (by omega : q≤x+d),s.copy hx hu,
    show p+(x+d-q)=x+(p+(a+d-q)-a) by omega] at c
  by_cases low : X.p x r<a
  · rw [move_lt low] at c ⊢
    exact (c.symm.same (by omega)).1.symm
  rw [move_ge (by omega : a≤X.p x r)] at c ⊢
  rw [c.symm.above h (by omega)];omega

theorem Approach.replay [R : Rank h] (w : Approach X Z a m g)
    (live : X.Live) (root : X.root=a) (top : X.top=m) (mx : X.Marked) (mz : Z.Marked)
    (s : Slide (X.expand n) Z a d m) (le : g X.n≤a+d)
    (path : ∀ r, 0<r → r<m → Chain Z r (a+d) (g X.n)) :
    X.expand (n+1) ≼ʳ Z := by
  have sh := live.shiftTerm mx n
  rw [root,top] at sh
  have h := live.root_w
  rw [root] at h
  have e := sh.rebase
  rw [h] at e
  have pre : Pre X.drop (X.expand (n+1)) := by
    rw [←expand_zero];exact X.expand_pre (Nat.zero_le _)
  have b := w.before
  have l := e.target
  have tip : Emb ((X.expand (n+1)).take X.n) Z
      (fun i => if i=X.n then a+d else g i) := by
    apply Emb.addTip live.npos l (by rw [←show X.drop.n=X.n-1 from drop_n _,pre.take_eq];exact w.front)
      (Nat.lt_of_lt_of_le (w.mono (by omega) (Nat.le_refl _)) le) (by have := s.le;rw [s.len];omega)
    intro r hr
    by_cases lo : r<m
    · rw [live.expand_seam (Nat.succ_pos n),seam,if_pos (by omega : r<X.top)]
      exact (path r hr lo).trans (w.path (Nat.le_refl _) hr (fun _ => lo))
    have hi := sh.high (by omega : m≤r)
    rw [h] at hi
    rw [hi,w.old (by have := w.pos;exact (X.expand n).lt this r),←s.high (by omega : m≤r)]
    exact .one _ _ _
  refine (e.combine tip s.emb ?_ ?_).rank mz
  · intro x hx
    rcases Nat.eq_or_lt_of_le hx with rfl|lt
    · rw [move_self,move_self,if_pos h]
    rw [move_lt lt,move_lt lt,if_neg (by omega),w.old lt]
  intro _
  rw [if_pos rfl,move_ge (by omega : a≤a+1)];omega

end BM.Table
