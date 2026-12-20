import BMFirstCopy
/-! Inheritance of a protected pair upon raising or projecting. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


structure Rising (P Q X Z C G : Table h) (d a s p q : Nat) (e f g : Nat → Nat)
    (r i y oldZ k : Nat) : Prop extends Update P Q X Z C G d a s p q e f g where
  hs : 1 < G.top
  early : i ≤ G.root
  newLo : G.root ≤ y
  newHi : y ≤ (Z.quotient G d).n
  row : 0 < r
  risk : r+1 < e i
  pair : Pair Q r i y
  source : Source P Q X Z G d y oldZ k
  fromRow : k ≤ r+1
  exactRow : Q.p y (r+1) = 0 → Q.p y r < G.root → k ≤ r

namespace Rising

theorem fix (w : Rising P Q X Z C G d a s p q e f g r i y z k) (t : Nat) : P.p i t = Q.p i t := by
  rcases Nat.eq_or_lt_of_le w.early with eq|lt
  · subst i
    exact w.old_anchor (.inl (Nat.lt_of_lt_of_le w.pair.lt w.newHi))
  exact w.frame lt _

theorem atSource (w : Rising P Q X Z C G d a s p q e f g r i y z k) :
    Chain P r z i := by
  apply w.source.path w.row w.fromRow w.early _ w.pair.path
  intro eq
  have he := w.risk
  rw [eq] at he
  have := (w.oldBook.at_root w.toPivot).limit w.toPivot w.hs
  omega

theorem sameEnd (w : Rising P Q X Z C G d a s p q e f g r i y z k) (eq : z = i) :
    Protected Q g r i y := by
  have he := w.early
  have lo := w.source.lower
  have low := w.newLo
  have eq' : y = (Z.quotient G d).n := by
    rcases Nat.eq_or_lt_of_le w.newHi with e'|lt
    · exact e'
    have := w.source.interior lt;have := w.lt;omega
  apply Protected.endpoint (w.ready w.pair.pos (by rw [(w.large w.hs).1];exact he)).1
    (by rw [show i=G.root by omega,w.atHead w.hs,eq']) w.pair.lt
  intro t ht _
  have hrow := w.fromRow
  rw [←w.source.copy (by omega : k ≤ t),eq,w.fix];omega

theorem pastPair (w : Rising P Q X Z C G d a s p q e f g r i y z k) (lt : i < z) : Pair P r i z :=
  ⟨w.pair.row,w.pair.pos,lt,Nat.le_trans w.source.upper w.beginX.le,w.atSource,
    by rw [w.source.copy w.fromRow,w.fix,w.pair.eq]⟩

theorem record (w : Rising P Q X Z C G d a s p q e f g r i y z k) : Node P e f i :=
  w.entry w.pair.pos (by rw [(w.large w.hs).1];exact w.early)

theorem protected_old (w : Rising P Q X Z C G d a s p q e f g r i y z k) (lt : i < z) :
    Protected P f r i z := w.record.safe w.row w.risk (w.pastPair lt)

theorem from_anchor (w : Rising P Q X Z C G d a s p q e f g r i y z k) : Chain P 1 G.root i :=
  w.original.forest (Nat.le_trans w.source.upper w.beginX.le)
    (w.original.marked.mono (Nat.le_trans w.source.upper w.beginX.le) w.atSource w.row)
    w.early w.source.lower

theorem xend (w : Rising P Q X Z C G d a s p q e f g r i y z k) (hj : 0 < j) (he : j ≤ G.root)
    (lt : j < z) (h : z ≤ f j) : X.n ≤ f j := by
  have r := (w.entry hj (by rw [(w.large w.hs).1];exact he)).region
  by_cases b : f j < X.n
  · rcases Nat.eq_or_lt_of_le he with eq|l
    · subst j
      have h1 := w.branch w.hs
      exact False.elim (r.stop b w.beginX.le h1.gt (Nat.le_trans (w.source.branch lt) h) h1.path)
    exact False.elim (r.stop b w.beginX.le l (Nat.le_trans w.source.lower h) (w.path w.hs))
  omega

end Rising
end BM.Table
