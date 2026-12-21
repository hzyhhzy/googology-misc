import ParenBudStep
/-!
Space for the continuation of a comparison. B holds all
the required prefix, and somewhere later a copy of the entire
term A beginning with a new occurrence of u.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Pre.expand (w : Pre P Q) (lt : P.n<Q.n) (k : Nat) : Pre P (Q.expand k) := by
  refine ⟨Nat.le_trans (by omega : P.n≤Q.n-1) (Q.drop_le k),?_⟩
  intro i hi r;rw [w.eq hi,expand_old (Nat.lt_of_le_of_lt hi lt)]

variable [R : Rank h]
structure Stock (X A B : Table h) (n u m d : Nat) : Prop where
  held : Stored X (n-1) B
  split : Detached B u m (n-1)
  late : n≤u+d
  slide : Slide A B u d m

theorem Trunk.stock (w : Trunk X n u m) (hh : m≤h)
    (head : ∀ r, 0<r → r≤m → X.p n r=u) (k : Nat) :
    ∃ B d, Stock X (X.expand k) B n u m d := by
  have l := w.live
  have lt := w.lt
  have h : 0<m := by have := w.high;omega
  have nx := w.start
  have d := w.detached
  rcases w.kind with pair|pair
  · have b := l.shiftTerm w.mx k
    have z := l.root_w
    rw [pair.1,pair.2] at b
    exact ⟨_,_,w.store (k+1),d.expand (by omega) (k+1),by have := pair.2;omega,b⟩
  let A := X.expand k
  let T := A.bud u m
  have za : u≤A.n := by unfold A;rw [l.expand_n];omega
  have wt := w.powerStep hh pair head k
  have mt : T.Marked := (w.mx.expand (k+1)).desc wt
  have a := bud_ctrl za w.pos h hh
  have rt : T.root=u := bud_root za w.pos h hh
  have live : T.Live := by unfold Live;rw [show T.top=m from a];exact h
  have sn := l.expand_n k
  have ca : n-1≤A.n := by unfold A;omega
  have le : n-1<T.n := by unfold T;rw [bud_n];omega
  have e : Pre (X.take (n-1)) T := (w.store k).pre.trans (A.bud_pre u m)
  have b := live.shiftTerm mt 0
  rw [expand_zero,show T.drop=A from bud_drop A u m,rt,show T.top=m from a] at b
  have det : Detached T u m (n-1) := (d.expand (by omega) k).bud hh
  have tn : T.n=A.n+1 := rfl
  refine ⟨T.expand 1,T.w,(w.store (k+1)).desc w.mx (by omega)
    (wt.trans (expand_desc live.npos 1)) (e.expand (by rw [take_n];omega) 1),
    det.expand le 1,by rw [←rt,live.root_w];omega,b⟩

theorem Poll.stock (w : Poll P m t u j X) (k : Nat) :
    ∃ B d, Stock (X.repin P.n t u) ((X.repin P.n t u).expand k) B P.n u m d :=
  w.candidate.trunk.stock w.candidate.height (fun _ h l => w.head h l) k

end BM.Table
