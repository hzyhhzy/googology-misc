import BMQuotient
/-!
At control 1 the shortened witness dominates one entire preceding
tree and the deleted interval consists of genuine repeated siblings.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

theorem Stage.sibling [R : Rank h] (w : Stage P C G d) :
    Sibling G.drop (P.quotient G d) (G.root-1) := by
  have h1 := w.live.pos
  have h2 := w.live.lt
  have h3 := w.extent.1
  have h4 : G.root-1+1 = G.root := by omega
  have hx : G.root-1 < G.drop.n := by rw [drop_n];omega
  have ht : ∀ i, G.root-1+1 < i → i ≤ G.drop.n → G.root-1 < G.drop.p i 1 := by
    intro i hi hi'
    rw [drop_n] at hi'
    rw [drop_p (by omega : i < G.n)]
    have := w.live.inside w.std.ordinary (by omega : G.root < i) (by omega)
    omega
  refine ⟨?_,w.proper.marked,.of_chain hx ht,w.fromAnchor,?_,ht,
    w.reaches.trans (G.desc_take _),?_⟩
  · apply take_same _ (Nat.le_of_lt hx) (by omega)
    intro i hi r
    rw [drop_p (by omega : i < G.n),w.common (by omega) (by omega),
      w.prior (by omega : i < G.n)]
  · rw [h4,drop_p h2,w.common (Nat.le_refl _) (fun _ => w.live),w.prior h2]
  intro eq
  have q := w.reaches.noLess
  rw [eq] at q
  exact q (drop_lex w.live.npos)

theorem Stage.sibling_root (w : Stage P C G d) (hs : G.top = 1) :
    P.p (G.root+d*G.w) 1 = P.p G.root 1 := by
  rcases Nat.eq_or_lt_of_le w.left with e|e
  · rw [e,←w.n,←hs]
    exact (w.head_ready e.symm).mid
  exact (w.deck e).high (Nat.le_of_eq hs)

theorem Stage.sibling_edge (w : Stage P C G d) (hs : G.top = 1) (hi : G.root ≤ i)
    (hi' : i ≤ (P.quotient G d).n) (hr : 0 < r) :
    P.p (i+d*G.w) r = move G.root (d*G.w) ((P.quotient G d).p i r) := by
  have h1 := w.live.pos
  have he := w.n
  rcases Nat.eq_or_lt_of_le w.left with e|e
  · rw [w.front e.symm,raise_n] at hi'
    rw [show i=G.root by omega, e,←he,w.front e.symm,(w.head_ready e.symm).high
      (by omega : G.top ≤ r),move_lt ((w.head_ready e.symm).small (by omega : G.top ≤ r))]
  have z := w.deck e
  rw [w.body e] at hi' ⊢
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · subst i
    rw [P.project_past z.past,move_lt (P.lt h1 _)]
    exact z.high (by omega)
  have ha := hi'
  rw [project_n,Nat.add_sub_cancel_left] at ha
  rcases Nat.eq_or_lt_of_le hi' with eq|lt2
  · have c : P.cutAt G.root (G.root+d*G.w) = 0 := by
      by_cases e1 : 0 < P.cutAt G.root (G.root+d*G.w)
      · have := (z.cut e1).2.1;omega
      omega
    have near := z.exact hr (by omega)
    rw [Nat.add_sub_cancel_left] at near
    have n : i+d*G.w = P.n := by rw [project_n,Nat.add_sub_cancel_left] at eq;omega
    rw [n,eq];exact near.symm
  rw [project_n,Nat.add_sub_cancel_left] at lt2
  rw [z.copy (by omega : G.root+d*G.w < i+d*G.w) (by omega),Nat.add_sub_cancel_left,
    Nat.add_sub_cancel,project_past _ (by rw [project_n,Nat.add_sub_cancel_left];omega)]

end BM.Table
