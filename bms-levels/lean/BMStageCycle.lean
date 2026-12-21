import BMCycle
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


namespace Deck

theorem near (w : Deck X a (a+d) s) (steady : ¬ X.Slips a (a+d) s) :
    let P := X.project a (a+d)
    (a ≤ P.root ∧ (a = P.root → s ≤ P.top) ∧ X.root = P.root+d) ∨
    (P.root ≤ a ∧ (P.root = a → P.top < s) ∧ X.root = P.root) := by
  dsimp only
  obtain ⟨h,j,k⟩ := w.steady steady
  rw [w.root_low steady,w.ctrl,h]
  by_cases lt : X.root < a
  · rw [sink_lt lt];omega
  by_cases hi : a+d ≤ X.root
  · rw [sink_ge w.av hi,Nat.add_sub_cancel_left];exact .inl ⟨by omega,fun _ => k (by omega),by omega⟩
  obtain ⟨ha,lo⟩ := j ⟨by omega,by omega⟩
  have z : Middle a (a+d) X.root := ⟨by omega,by omega⟩
  rw [sink_middle z];omega

theorem tall (w : Deck X a v s) (steady : ¬ X.Slips a v s) (hs : 1 < s)
    (ht : (X.project a v).top ≤ 1) : a < (X.project a v).p (X.project a v).n 1 := by
  rw [w.ctrl,(w.steady steady).1] at ht
  have l : 0 < X.top := w.live
  have e : X.top = 1 := by omega
  have h : v < X.root := by
    have lim := (w.steady steady).2.2
    have n : X.root ≠ v := by intro eq;have := lim eq;omega
    have lt := w.first
    rw [←e,←w.live.root_eq] at lt
    omega
  rw [show 1=(X.project a v).top by rw [w.ctrl,(w.steady steady).1,e],
    ←w.positive.root_eq,w.root_low steady,sink_ge w.av (Nat.le_of_lt h)];have := w.av;omega

end Deck

namespace Stage

theorem reserve (w : Stage X C G d) (body : G.root+d*G.w < C.n) (hs : 1 < G.top)
    (steady : ¬X.Slips G.root (G.root+d*G.w) G.top)
    (lt : G ≺ₗ X.quotient G d) :
    ∃ t, G.root ≤ t ∧ Reserve (X.quotient G d) G t := by
  have h : G.root < (X.quotient G d).n := by rw [w.body body];exact (w.deck body).past
  have b := w.returns.branch h
  have hb := b.gt
  have h1 := b.path.le
  have h2 := w.extent.2.1
  refine ⟨_,by exact Nat.le_sub_one_of_lt hb,b.twig,?_,X.quotient G d,G,_,
    id,Rebase.id _ (by omega),Rebase.id _ (by omega),?_,w.proper.marked,
    fun r => w.proper.go (R := r) w.std lt⟩
  · by_cases hi : 1 < (X.quotient G d).top
    · exact .inr hi
    have hp := (w.deck body).tall steady hs (by rw [←w.body body];omega)
    rw [←w.body body] at hp
    left
    by_cases eq : (X.quotient G d).child G.root (X.quotient G d).n = (X.quotient G d).n
    · have e := b.edge
      rw [eq] at e;omega
    omega
  apply take_same _ (by omega) (by omega)
  intro i hi r
  rw [w.past (by omega : i < (X.quotient G d).n),w.prior (by omega : i < G.n)]

theorem cycle (w : Stage X C G d) (body : G.root+d*G.w < C.n) (hs : 1 < G.top)
    (steady : ¬X.Slips G.root (G.root+d*G.w) G.top) :
    Cycle X (X.quotient G d) G d := by
  have e := w.deck body
  have n := w.extent.2.1
  have len : X.n = (X.quotient G d).n+d*G.w := by
    rw [w.width];have := e.endV;omega
  have top : X.top = (X.quotient G d).top := by rw [w.body body,e.ctrl,(e.steady steady).1]
  have start : G.root < (X.quotient G d).n := by rw [w.body body];exact e.past
  refine ⟨w.input.marked,w.proper.marked,w.std.marked,w.live,w.qlive,start,n,len,
    fun _ hi r => (w.past hi r).trans (w.prior (Nat.lt_of_lt_of_le hi n) r),
    fun _ hi r => w.prev hi r,top,?_,?_,w.above.imp_right (w.reserve body hs steady)⟩
  · intro r hr
    by_cases zero : r = 0
    · rw [zero,base,base,move_ge (by omega : G.root ≤ (X.quotient G d).n-1)];omega
    rw [w.body body]
    have v := e.low (by omega : 0 < r) (by rw [(e.steady steady).1,top];exact hr)
    rw [Nat.add_sub_cancel_left] at v
    exact v.symm
  rw [w.body body]
  exact e.near steady

end Stage
end BM.Table
