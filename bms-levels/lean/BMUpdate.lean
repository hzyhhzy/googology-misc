import BMEdit
/-! How to carry each reference record through one step. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


def newRow (a p q : Nat) (e : Nat → Nat) (i : Nat) :=
  if i ≤ a then e i else if i ≤ q then 2 else e (p+(i-q))

def newEnd (Q : Table h) (H x u p q : Nat) (f : Nat → Nat) (i : Nat) :=
  if i < H then (if f i = x then u else min (f i) (H-1))
  else if i = H ∧ H ≤ q then u
  else if i ≤ q then Q.treeEnd i else q+(f (p+(i-q))-p)

structure Update (P Q X Z C G : Table h) (d a s p q : Nat) (e f g : Nat → Nat) : Prop
    extends Edit P Q X Z C G d a s p q where
  oldBook : Book P e f
  frontEnd : ∀ ⦃i⦄, i < G.root → g i =
    if f i = X.n then (Z.quotient G d).n else min (f i) (G.root-1)
  atHead : 1 < G.top → g G.root = (Z.quotient G d).n
  garden : ∀ ⦃i⦄, G.root < i → i ≤ q → g i = Q.treeEnd i
  tailEnd : TailRecord P p q f g

theorem Edit.update (w : Edit P Q X Z C G d a s p q) (book : Book P e f) :
    Update P Q X Z C G d a s p q e f
      (newEnd Q G.root X.n (Z.quotient G d).n p q f) := by
  have uq := w.slot.right
  have := w.span.1
  have := w.live.pos
  refine ⟨w,book,fun _ h => if_pos h,?_,?_,?_⟩
  · intro hs
    have := (w.large hs).1
    simp [newEnd,show G.root ≤ q by omega]
  · intro i hi hq
    simp [newEnd,Nat.ne_of_gt hi,Nat.not_lt_of_ge (Nat.le_of_lt hi),hq]
  intro t ht _
  rw [newEnd,if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

namespace Update

theorem entry (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a) :
    Node P e f i := w.oldBook.node hi (Nat.le_trans ha (Nat.le_trans w.slot.left w.slot.le))

theorem beforeRoot (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i)
    (ha : i < G.root) : Node P e f i :=
  w.entry hi (by have := w.span.1;omega)

theorem bound (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a) :
    f i ≤ X.n := by
  by_cases le : X.n ≤ f i
  · exact Nat.le_of_eq ((w.entry hi ha).force w.toPivot
      (Nat.le_trans ha w.span.2.1) le).1
  omega

theorem earlier (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a)
    (lt : f i < X.n) : f i ≤ p := by
  have z := w.entry hi ha
  rcases w.kind with ⟨_,ea,_,ep,_⟩|⟨_,ea,_,ep,_,ref⟩
  · by_cases le : p < f i
    · exact False.elim (z.region.stop lt w.beginX.le (by have := w.lt;omega :
        i < G.root+d*G.w) (by omega) (w.trailTo.pre w.beginX (Nat.le_refl _)))
    omega
  rw [ep];exact ref.after z (by omega)

theorem out (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a)
    (hy : p < y) (he : y ≤ f i) :
    G.top = 1 ∧ f i = X.n ∧ i < G.root ∧ g i = (Z.quotient G d).n := by
  have eq := w.bound hi ha
  have z := w.entry hi ha
  rcases w.kind with ⟨hs,ea,_⟩|⟨_,ea,_,ep,_,ref⟩
  · have eq' : f i = X.n := by
      by_cases lt : f i < X.n
      · have := w.earlier hi ha lt;omega
      omega
    have h1 : i < G.root := by omega
    exact ⟨hs,eq',h1,by rw [w.frontEnd h1,if_pos eq']⟩
  have := ref.after z (by omega : i ≤ G.root);omega

theorem holds (w : Update P Q X Z C G d a s p q e f g) (hi : 0 < i) (ha : i ≤ a)
    (hx : X.n ≤ f i) :
    Z = X ∧ X.n+q = (Z.quotient G d).n+p ∧ g i = (Z.quotient G d).n := by
  have z := w.entry hi ha
  have hi' := Nat.le_trans ha w.span.2.1
  have eq := (z.force w.toPivot hi' hx).1
  have en : g i = (Z.quotient G d).n := by
    rcases Nat.eq_or_lt_of_le hi' with e|lt
    · subst i
      apply w.atHead
      rcases w.kind with ⟨_,ea,_⟩|⟨hs,_⟩
      · omega
      exact hs
    rw [w.frontEnd lt,if_pos eq]
  rcases w.kind with ⟨_,ea,_,ep,eq',ez⟩|⟨_,_,_,ep,eq',ref⟩
  · exact ⟨ez,by have := w.width;have := w.live.pos;omega,en⟩
  obtain ⟨ex,ec,_⟩ := ref.closed (ref.noActive z hi' hx)
  exact ⟨ex,by omega,en⟩

end Update
end BM.Table
